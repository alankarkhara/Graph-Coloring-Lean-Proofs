import Search7
namespace Red
set_option maxHeartbeats 2500000
def first (g : Graph) (S : L) (r : Nat) := (candidates g r).find? (test g S r)
def run (g : Graph) (S : L) : L → L
| [] => S
| r::rs => match first g S r with
  | none => run g S rs
  | some f => run g (diff S (labels.map f)) rs
theorem executes (g : Graph) (S l : L) : Scan g S l (run g S l) := by
  induction l generalizing S with
  | nil => exact .done _
  | cons r l ih =>
    rw [run]
    cases h : first g S r with
    | none =>
      refine .skip (fun z => ?_) (ih S)
      obtain ⟨f,hf,k⟩ := List.any_eq_true.mp (found.mpr z)
      exact List.find?_eq_none.mp h f hf k
    | some f =>
      have t := List.find?_some h
      simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,inside] at t
      exact .take ⟨f,rfl,t.1.1.2,t.2⟩ t.1.1.1 (fun _ hx => t.1.2 _ hx) (ih _)
def watch (g : Graph) (S q : L) := ∀ x ∈ S, Low g S x → x ∈ q
def potential (S q : L) := 5*S.length + q.length
def active (g : Graph) (S : L) (x : Nat) :=
  decide (x ∈ S ∧ (inter (g.nb x) S).length ≤ 2)
variable {g : Graph} {S q : L} {x : Nat}
theorem dropOne (h : active g S x = true) :
    Step g S (diff S [x]) :=
  .del _ _ (by simpa using (of_decide_eq_true h).1) (.one _ (of_decide_eq_true h).2)
theorem fuel (q : L) (h : active g S x = true) :
    potential (diff S [x]) (g.nb x ++ q) < potential S (x::q) := by
  have := decr (dropOne h)
  have := g.four x
  simp only [potential,List.length_cons,List.length_append]
  omega
def loop (g : Graph) (S q : L) : L × Nat :=
  match q with
  | [] => (S,0)
  | x::xs =>
    let p := if _h : active g S x then loop g (diff S [x]) (g.nb x ++ xs) else loop g S xs
    (p.1,p.2+1)
termination_by potential S q
decreasing_by
  · apply fuel; assumption
  · simp [potential]
theorem queue (g : Graph) (S q : L) (hw : watch g S q) :
    (∃ n, Peeling g S (loop g S q).1 n) ∧ (loop g S q).2 ≤ potential S q := by
  cases q with
  | nil =>
    rw [loop]
    exact ⟨⟨0,.done (fun x hx k => by have := hw x hx k; contradiction)⟩,Nat.zero_le _⟩
  | cons x xs =>
    rw [loop]
    by_cases h : active g S x = true
    · have lt := fuel xs h
      have w : watch g (diff S [x]) (g.nb x ++ xs) := by
        intro y hy low
        obtain ⟨ys,ne⟩ := memD.mp hy
        by_cases e : y ∈ g.nb x
        · exact List.mem_append.mpr (.inl e)
        have eq : inter (g.nb y) (diff S [x]) = inter (g.nb y) S := by
          apply List.filter_congr
          intro z hz
          have nz : z ≠ x := by intro k; subst z; exact e (g.sym _ _ hz)
          simp [inside,nz]
        unfold Low at low
        rw [eq] at low
        rcases List.mem_cons.mp (hw _ ys low) with a|b
        · exact False.elim (ne (by simp [a]))
        · exact List.mem_append.mpr (.inr b)
      obtain ⟨⟨n,p⟩,k⟩ := queue g _ _ w
      obtain ⟨m,l⟩ := of_decide_eq_true h
      simp only [dif_pos h]
      exact ⟨⟨n+1,.pop m l p⟩,Nat.lt_of_le_of_lt k lt⟩
    · have lt : potential S xs < potential S (x::xs) := by simp [potential]
      have w : watch g S xs := by
        intro y hy k
        rcases List.mem_cons.mp (hw _ hy k) with rfl|m
        · exact False.elim (h (decide_eq_true ⟨hy,k⟩))
        exact m
      obtain ⟨p,k⟩ := queue g _ _ w
      simp only [dif_neg h]
      exact ⟨p,Nat.lt_of_le_of_lt k lt⟩
termination_by potential S q
def probes (g : Graph) := tot (fun r => (candidates g r).length)
theorem probesBound (g : Graph) (l : L) : probes g l ≤ l.length*85^24 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    unfold probes at *
    rw [tot,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (bounded g x)
def residual (g : Graph) (S : L) := loop g (run g S S) (run g S S)
theorem schedule (g : Graph) (S : L) :
    Ends g S (residual g S).1 ∧
    probes g S + (residual g S).2 ≤ S.length*(85^24+6) := by
  have p := executes g S S
  let D := run g S S
  obtain ⟨⟨n,q⟩,k⟩ := queue g D D (fun _ h _ => h)
  have mono {V W : L} (b : Path g V W) : W.length ≤ V.length := by
    induction b with
    | refl => exact Nat.le_refl _
    | next s _ ih => exact Nat.le_trans ih (Nat.le_of_lt (decr s))
  have m : D.length ≤ S.length := mono (scanned p).1
  refine ⟨(scanEnd p q).1,?_⟩
  rw [Nat.mul_add]
  apply Nat.add_le_add (probesBound g S)
  change (loop g D D).2 ≤ _
  unfold potential at k
  omega
#print axioms schedule
end Red
