import SmallCut
import Interface
namespace Grid.Cut
def mismatch (x y : Bool) : Nat := if x=y then 0 else 1
def via (a b z m : Bool) := mismatch a z + mismatch b z + 2*mismatch z m
theorem eliminate (a b z m : Bool) :
    via a b z m = mismatch a m + mismatch b m +
      (if z=m then 0 else 2*(mismatch a z + mismatch b z)) := by
  cases a <;> cases b <;> cases z <;> cases m <;> decide
structure Center where
  ones : Nat
  flipped : Bool
def cost (x : Center) := if x.flipped then 6-x.ones else x.ones
def spend (xs : List Center) := Linked.total (xs.map cost)
def counts (xs : List Center) := xs.map Center.ones
theorem optimal (xs : List Center) :
    Linked.total (counts xs) ≤ spend xs + 2*Linked.savings (counts xs) := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    change a.ones + Linked.total (counts xs) ≤ cost a + spend xs + 2*((a.ones-3)+Linked.savings (counts xs))
    unfold cost; split <;> omega
theorem strict (xs : List Center) (h : Linked.total (counts xs) ≤ 2)
    (p : spend xs ≤ Linked.total (counts xs)+1) : ∀ x ∈ xs, x.flipped=false := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    change a.ones + Linked.total (counts xs) ≤ 2 at h
    change cost a + spend xs ≤ a.ones + Linked.total (counts xs)+1 at p
    unfold cost at p
    split at p
    · omega
    · rename_i e
      intro x hx
      rcases List.mem_cons.mp hx with rfl|u
      · exact Bool.eq_false_iff.mpr e
      exact ih (by omega) (by omega) x u
theorem reduce (s e direct extra : Nat) (xs : List Center)
    (fewS : s≤4) (forest : e≤s-1)
    (balance : direct + Linked.total (counts xs) + 2*e = 4*s)
    (inc : Linked.total (counts xs) ≤ 2*s)
    (cap : ∀ d ∈ counts xs, d≤6)
    (repeatCap : e>0 → ∀ d ∈ counts xs, d≤s+1)
    (small : direct + spend xs + extra ≤ 4) :
    s≤1 ∧ (s=1 → extra=0 ∧ ∀ x ∈ xs, x.flipped=false) := by
  have q := optimal xs
  have h : s≤1 := by
    by_cases a : 2≤s
    · have := Linked.cost s e (counts xs) a fewS (by omega) inc cap repeatCap
      omega
    omega
  refine ⟨h,?_⟩
  intro one
  have zero (l : List Nat) (k : Linked.total l≤2) : Linked.savings l=0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [Linked.total] at k
      rw [Linked.savings,ih (by omega)]; omega
  rw [zero _ (by omega)] at q
  exact ⟨by omega,strict xs (by omega) (by omega)⟩
#print axioms reduce
end Grid.Cut
