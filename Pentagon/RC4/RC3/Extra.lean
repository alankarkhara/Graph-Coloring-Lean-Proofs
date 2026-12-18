import Census
open Chain Cut Boundary
namespace Census
def sane (m : Bool) : Prop :=
  (order m).Nodup ∧ (order m).length = size m ∧
  (order m).all (fun j => j < size m) = true ∧
  links m = (if m then edges1 else edges0) ∧
  (localCycles m).Nodup
instance (m : Bool) : Decidable (sane m) := by unfold sane; infer_instance
theorem saneBlocks : sane false ∧ sane true := by native_decide
theorem distinctFive : five.Nodup := by native_decide
theorem sets : ws.Nodup ∧ normal.Nodup ∧
    (contexts 0).Nodup ∧ (contexts 1).Nodup ∧ (contexts 2).Nodup := by native_decide
theorem uniqueWords (r : Nat) (h : r ≤ 2) :
    (contexts r).Nodup := by
  match r with
  | 0 => exact sets.2.2.1
  | 1 => exact sets.2.2.2.1
  | 2 => exact sets.2.2.2.2
  | _+3 => omega
#print axioms distinctFive
#print axioms sets
end Census
