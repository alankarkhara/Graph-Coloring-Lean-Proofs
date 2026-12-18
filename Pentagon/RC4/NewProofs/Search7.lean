import Scan
namespace Red
set_option maxHeartbeats 2000000
def ball (f : Nat → L) (x : Nat) : Nat → L
| 0 => [x]
| n+1 => [x] ++ (f x).bind (fun y => ball f y n)
theorem reaches : labels.all (fun i => (ball adj 7 3).contains i) = true ∧
    (ball adj 7 2).all (fun i => decide (6 ≤ i ∨ i=5)) = true := by native_decide
theorem bindBound {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ a, (f a).length ≤ k) : (l.bind f).length ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.bind_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    have := h a
    omega
def radius : Nat → Nat | 0 => 1 | n+1 => 1+4*radius n
theorem ballBound (g : Graph) (x n : Nat) : (ball g.nb x n).length ≤ radius n := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [ball,List.length_append,radius]
    exact Nat.add_le_add_left (Nat.le_trans (bindBound _ _ _ ih) (Nat.mul_le_mul_right _ (g.four x))) _
variable {g : Graph} {A S : L}
theorem reachImage (a : Block g A) (n x : Nat) (hx : x ∈ labels) {i : Nat}
    (hi : i ∈ ball adj x n) : a.f i ∈ ball g.nb (a.f x) n := by
  induction n generalizing x with
  | zero => simp [ball] at hi; simp [ball,hi]
  | succ n ih =>
    simp only [ball,List.mem_append,List.mem_bind] at hi ⊢
    rcases hi with h | ⟨y,hy,h⟩
    · exact Or.inl (by simp [List.eq_of_mem_singleton h])
    have k := (a.rows x hx).mem_iff.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩)
    exact Or.inr ⟨_,(memI.mp k).1,ih y (adjMem hx hy) h⟩
abbrev Code := Nat → Nat
def assignments (b : L) : L → List Code
| [] => [fun _ => 0]
| i::l => b.bind fun x => (assignments b l).map fun f j => if j=i then x else f j
theorem covers (b l : L) (f : Code) (h : ∀ i ∈ l, f i ∈ b) :
    ∃ d ∈ assignments b l, ∀ i ∈ l, d i=f i := by
  induction l with
  | nil => exact ⟨fun _ => 0,by simp [assignments],by simp⟩
  | cons i l ih =>
    obtain ⟨d,hd,k⟩ := ih (fun j hj => h j (by simp [hj]))
    refine ⟨fun j => if j=i then f i else d j,
      List.mem_bind.mpr ⟨_,h i (by simp),List.mem_map.mpr ⟨d,hd,rfl⟩⟩,?_⟩
    intro j hj
    by_cases e : j=i
    · simp [e]
    · simpa [e] using k j (by simpa [e] using hj)
theorem number (b l : L) (h : b.length ≤ 85) : (assignments b l).length ≤ 85^l.length := by
  induction l with
  | nil => simp [assignments]
  | cons i l ih =>
    rw [assignments,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (85^l.length) h)
    apply bindBound
    intro x
    simpa using ih
def test (g : Graph) (S : L) (r : Nat) (f : Code) :=
  let A := labels.map f
  decide (f 7=r) && decide A.Nodup && A.all (inside S) &&
    labels.all (fun i => decide ((inter (g.nb (f i)) A).Perm ((adj i).map f)))
def candidates (g : Graph) (r : Nat) := assignments (ball g.nb r 3) labels
def search (g : Graph) (S : L) (r : Nat) := (candidates g r).any (test g S r)
theorem bounded (g : Graph) (r : Nat) : (candidates g r).length ≤ 85^24 :=
  number _ labels (ballBound g r 3)
theorem found {r : Nat} : search g S r = true ↔ Root g S r := by
  unfold search
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f,_,h⟩
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,inside] at h
    exact ⟨_,fun _ hx => h.1.2 _ hx,⟨f,rfl,h.1.1.2,h.2⟩,h.1.1.1⟩
  · rintro ⟨A,sub,a,ha⟩
    have h : ∀ i ∈ labels, a.f i ∈ ball g.nb r 3 := by
      intro i hi
      rw [←ha]
      exact reachImage a 3 7 (by decide) (by simpa using List.all_eq_true.mp reaches.1 i hi)
    obtain ⟨f,hf,k⟩ := covers _ labels _ h
    have e : labels.map f = A := (List.map_congr_left k).trans a.image.symm
    refine ⟨f,hf,?_⟩
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,inside,e]
    refine ⟨⟨⟨(k 7 (by decide)).trans ha,a.nd⟩,fun _ hx => sub hx⟩,?_⟩
    intro i hi
    rw [k i hi,List.map_congr_left (show ∀ j ∈ adj i, f j = a.f j from fun j hj => k j (adjMem hi hj))]
    exact a.rows i hi
#print axioms found
end Red
