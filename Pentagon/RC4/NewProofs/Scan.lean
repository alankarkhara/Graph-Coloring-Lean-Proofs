import GridPeel
namespace Red
set_option maxHeartbeats 2000000
variable {g : Graph} {S T U : L}
def Root (g : Graph) (S : L) (r : Nat) := ∃ A, A ⊆ S ∧ ∃ a : Block g A, a.f 7=r
def Free (g : Graph) (S : L) := ∀ A, A ⊆ S → Block g A → False
theorem rooted (a : Block g S) : a.f 7 ∈ S := by
  have h : a.f 7 ∈ labels.map a.f := List.mem_map.mpr ⟨7,by decide,rfl⟩
  exact (congrArg (fun l : L => a.f 7 ∈ l) a.image).mpr h
theorem smaller {r : Nat} (h : Root g T r) (sub : T ⊆ S) : Root g S r := by
  obtain ⟨A,k,a,ha⟩ := h
  exact ⟨A,fun _ hx => sub (k hx),a,ha⟩
inductive Scan (g : Graph) : L → L → L → Prop where
| done (S : L) : Scan g S [] S
| skip {S T l : L} {r : Nat} (h : ¬ Root g S r) (p : Scan g S l T) : Scan g S (r::l) T
| take {S T A l : L} {r : Nat} (a : Block g A) (ha : a.f 7=r) (sub : A ⊆ S)
    (p : Scan g (diff S A) l T) : Scan g S (r::l) T
theorem canScan (g : Graph) (S l : L) : ∃ T, Scan g S l T := by
  induction l generalizing S with
  | nil => exact ⟨S,.done S⟩
  | cons r l ih =>
    by_cases h : Root g S r
    · obtain ⟨A,sub,a,ha⟩ := h
      obtain ⟨T,p⟩ := ih (diff S A)
      exact ⟨T,.take a ha sub p⟩
    · obtain ⟨T,p⟩ := ih S
      exact ⟨T,.skip h p⟩
theorem scanned {l : L} (p : Scan g S l T) :
    Path g S T ∧ ∀ r ∈ l, ¬Root g T r := by
  induction p with
  | done => exact ⟨.refl _,by simp⟩
  | skip h _ ih =>
    refine ⟨ih.1,?_⟩
    intro r hr k
    rcases List.mem_cons.mp hr with rfl|e
    · exact h (smaller k ih.1.sub)
    exact ih.2 r e k
  | take a ha sub _ ih =>
    refine ⟨.next (.del _ _ sub (.block a)) ih.1,?_⟩
    intro r hr k
    rcases List.mem_cons.mp hr with rfl|e
    · obtain ⟨B,s,b,hb⟩ := k
      have z := (memD.mp (ih.1.sub (s (rooted b)))).2
      rw [hb,←ha] at z
      exact z (rooted a)
    exact ih.2 r e k
theorem free (p : Scan g S S T) : Free g T := by
  intro A sub a
  obtain ⟨q,k⟩ := scanned p
  exact k _ (q.sub (sub (rooted a))) ⟨A,sub,a,rfl⟩
inductive Peeling (g : Graph) : L → L → Nat → Prop where
| done {S : L} (h : ∀ x ∈ S, ¬Low g S x) : Peeling g S S 0
| pop {S T : L} {x n : Nat} (hx : x ∈ S) (low : Low g S x)
    (p : Peeling g (diff S [x]) T n) : Peeling g S T (n+1)
theorem canPeel (g : Graph) (S : L) : ∃ T n, Peeling g S T n := by
  by_cases h : ∃ x ∈ S, Low g S x
  · obtain ⟨x,hx,k⟩ := h
    have _lt := decr (Step.del S [x] (by simpa using hx) (.one x k))
    obtain ⟨T,n,p⟩ := canPeel g (diff S [x])
    exact ⟨T,n+1,.pop hx k p⟩
  · exact ⟨S,0,.done (by simpa using h)⟩
termination_by S.length
theorem peeled {n : Nat} (p : Peeling g T U n) :
    Path g T U ∧ n ≤ T.length ∧ ∀ x ∈ U, ¬Low g U x := by
  induction p with
  | done h => exact ⟨.refl _,Nat.zero_le _,h⟩
  | pop hx low _ ih =>
    have s := Step.del _ [_] (by simpa using hx) (.one _ low)
    exact ⟨.next s ih.1,Nat.lt_of_le_of_lt ih.2.1 (decr s),ih.2.2⟩
theorem scanEnd {n : Nat} (p : Scan g S S T) (q : Peeling g T U n) :
    Ends g S U ∧ n ≤ S.length := by
  obtain ⟨r,k,h⟩ := peeled q
  have a := (scanned p).1
  have mono {V W : L} (b : Path g V W) : W.length ≤ V.length := by
    induction b with
    | refl => exact Nat.le_refl _
    | next s _ ih => exact Nat.le_trans ih (Nat.le_of_lt (decr s))
  refine ⟨⟨a.chain r,?_⟩,Nat.le_trans k (mono a)⟩
  intro V st
  cases st with
  | del A sub e =>
    cases e with
    | one x low => exact h x (sub (by simp)) low
    | block b => exact free p A (fun _ hx => r.sub (sub hx)) b
#print axioms scanEnd
end Red
