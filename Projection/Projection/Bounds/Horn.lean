import Std
namespace Horn
-- Only x_0,...,x_(n-1) and y_0,...,y_n are used. All are visible.
def chain (n : Nat) (x y : Nat → Prop) :=
 ∀ i, i < n → x i → y i → y (i+1)
theorem forced (n : Nat) (x y : Nat → Prop) (h : chain n x y)
 (start : y 0) (allOn : ∀ i, i < n → x i) : y n := by
 have step (j : Nat) (le : j ≤ n) : y j := by
   induction j with
   | zero => exact start
   | succ i ih => exact h i le (allOn i le) (ih (by omega))
 exact step n (Nat.le_refl _)
theorem omitInput (n k : Nat) (hk : k < n) :
 ∃ x y, chain n x y ∧ y 0 ∧ ¬ y n ∧ ∀ i, i < n → i ≠ k → x i := by
 refine ⟨fun i => i ≠ k,fun j => j ≤ k,?_,Nat.zero_le _,Nat.not_le_of_lt hk,fun _ _ e => e⟩
 intro i _ different le
 change i ≠ k at different
 change i ≤ k at le
 change i+1 ≤ k
 omega
theorem omitStart (n : Nat) :
 ∃ x y, chain n x y ∧ ¬ y n ∧ ∀ i, i < n → x i :=
 ⟨fun _ => True,fun _ => False,fun _ _ _ h => h,id,fun _ _ => trivial⟩
theorem omitEnd (n : Nat) :
 ∃ x y, chain n x y ∧ y 0 ∧ ∀ i, i < n → x i :=
 ⟨fun _ => True,fun _ => True,fun _ _ _ _ => trivial,trivial,fun _ _ => trivial⟩
#print axioms forced
#print axioms omitInput
#print axioms omitStart
#print axioms omitEnd
end Horn
