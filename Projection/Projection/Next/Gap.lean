import Std
namespace Gap
-- x,y,z count ones on {2}, {6}, {3,4}. Costs for both orders of
-- the two non-free classes in partitions 0012201 and 0012202.
theorem twoPartitions (x y z : Nat) (a : x ≤ 1) (b : y ≤ 1) (c : z ≤ 2) :
 x+y+(2-z) ≤ 1 ∨ z+(2-(x+y)) ≤ 1 ∨
 x+(3-(z+y)) ≤ 1 ∨ z+y+(1-x) ≤ 1 := by omega
-- Cost of assigning zero to the first and one to the second, or reversing.
theorem pairBound (a b x y : Nat) (h : x ≤ a) (k : y ≤ b) :
 min (x+(b-y)) (y+(a-x)) ≤ (a+b)/2 := by omega
theorem balanced (a b : Nat) :
 (a+b)/2 ≤ a/2 + (b-b/2) := by omega
#print axioms twoPartitions
#print axioms pairBound
#print axioms balanced
end Gap
