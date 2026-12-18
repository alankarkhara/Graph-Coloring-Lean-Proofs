import Separation
namespace Grid
open Node V
set_option maxHeartbeats 10000000
theorem noTri (x y z : V) (h : edge x y) (k : edge y z) (m : edge z x) : False := by
  cases x <;> cases y <;> cases z <;> simp [edge] at * <;> omega
theorem noSquare (x y z w : V) (h : edge x y) (k : edge y z) (m : edge z w) (p : edge w x)
    (n : x≠z) (q : y≠w) : False := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp [edge] at * <;> omega
end Grid
