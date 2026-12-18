import Plan9
namespace Red
set_option maxHeartbeats 2500000
variable {g : Graph} {S T A : L} {l : Plan}
def overwrite (A : L) (c d : Color) : Color := fun x => if x ∈ A then d x else c x
def safeLocal (g : Graph) (S A : L) (c d : Color) :=
  A.all (fun x => (g.nb x).all (fun y => decide (y ∈ S → d x ≠ overwrite A c d y)))
theorem candidate (e : Eligible g S A) (c : Color) :
    ∃ d ∈ palette A, safeLocal g S A c d=true := by
  obtain ⟨u,p,k⟩ := localColor e c
  obtain ⟨d,m,h⟩ := paletteFull A u
  refine ⟨d,m,?_⟩
  simp only [safeLocal,List.all_eq_true,decide_eq_true_eq]
  intro x hx y hy v
  rw [h x hx,overwrite]
  split
  · rename_i i; rw [h y i]; exact p x hx y i hy
  · rename_i i; exact k x hx y hy v i
def recoverStep (g : Graph) (S A : L) (c : Color) : Color :=
  overwrite A c (((palette A).find? (safeLocal g S A c)).getD c)
theorem recoverValid (e : Eligible g S A) (c : Color) (h : Proper g (diff S A) c) :
    Proper g S (recoverStep g S A c) ∧ ∀ x ∈ diff S A, recoverStep g S A c x=c x := by
  unfold recoverStep
  cases f : (palette A).find? (safeLocal g S A c) with
  | none =>
    obtain ⟨d,m,u⟩ := candidate e c
    exact False.elim (List.find?_eq_none.mp f d m u)
  | some d =>
    have k := List.find?_some f
    simp only [safeLocal,List.all_eq_true,decide_eq_true_eq] at k
    change Proper g S (overwrite A c d) ∧ ∀ x ∈ diff S A, overwrite A c d x=c x
    refine ⟨?_,fun x hx => if_neg (memD.mp hx).2⟩
    intro x hx y hy a
    by_cases p : x ∈ A
    · rw [show overwrite A c d x=d x from if_pos p]; exact k x p y a hy
    by_cases q : y ∈ A
    · rw [show overwrite A c d y=d y from if_pos q]; exact Ne.symm (k y q x (g.sym x y a) hx)
    rw [show overwrite A c d x=c x from if_neg p,show overwrite A c d y=c y from if_neg q]
    exact h x (memD.mpr ⟨hx,p⟩) y (memD.mpr ⟨hy,q⟩) a
def extendPlan (g : Graph) (S : L) (c : Color) : Plan → Color
| [] => c
| A::xs => recoverStep g S A (extendPlan g (diff S A) c xs)
theorem extendValid (p : ValidPlan g S T l) (c : Color) (h : Proper g T c) :
    Proper g S (extendPlan g S c l) ∧ ∀ x ∈ T, extendPlan g S c l x=c x := by
  induction p with
  | stop => exact ⟨h,fun _ _ => rfl⟩
  | push _ e k ih =>
    obtain ⟨a,b⟩ := ih h
    obtain ⟨u,v⟩ := recoverValid e _ a
    exact ⟨u,fun x hx => (v x ((planSize k).2 hx)).trans (b x hx)⟩
def reverseWork (l : Plan) := Grid.totalBy (fun A => 1+(palette A).length) l
theorem reverseBound (p : ValidPlan g S T l) :
    reverseWork l ≤ l.length*(1+3^24) := by
  induction p with
  | stop => exact Nat.le_refl _
  | @push S T A l _ e _ ih =>
    have k : A.length≤24 := by
      cases e with
      | one => simp
      | block b => rw [size b]; decide
    have bound : 3^A.length≤3^24 := Nat.pow_le_pow_right (by decide) k
    change 1+(palette A).length+reverseWork l ≤ l.length.succ*(1+3^24)
    rw [paletteSize,Nat.succ_mul]; omega
def work (g : Graph) (S : L) := probes g S + (residual g S).2 + reverseWork (plan g S)
theorem explicitNine (g : Graph) (S : L) :
    Verified g S (residual g S).1 (residual g S).2 ∧
    ValidPlan g S (residual g S).1 (plan g S) ∧
    work g S ≤ S.length*(85^24+6+(1+3^24)) ∧
    ∀ c, Proper g (residual g S).1 c → Proper g S (extendPlan g S c (plan g S)) ∧
      ∀ x ∈ (residual g S).1, extendPlan g S c (plan g S) x=c x := by
  have p := planned g S
  refine ⟨theoremNine g S,p,?_,fun c h => extendValid p c h⟩
  unfold work
  rw [Nat.mul_add S.length (85^24+6)]
  exact Nat.add_le_add (schedule g S).2 (Nat.le_trans (reverseBound p)
    (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_right _ _) (planSize p).1)))
theorem adjacencyColor {t : Nat} (e : Encoding t g S) :
    Proper g S (extendPlan g S (fun _ => 0) (plan g S)) ∧
    work g S ≤ S.length*(85^24+6+(1+3^24)) := by
  have q := explicitNine g S
  exact ⟨(q.2.2.2 _ (by rw [(labelFree e).1]; simp [Proper])).1,q.2.2.1⟩
#print axioms explicitNine
#print axioms adjacencyColor
end Red
