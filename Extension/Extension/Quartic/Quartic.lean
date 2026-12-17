import Std
namespace Quartic
abbrev C := Fin 3
abbrev ok (a b c : C) := a = b ∨ b = c ∨ a = c
abbrev free (a b c d : C) (x : C) := x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d
theorem three : ∀ a b c d : C,
    (ok a b c ∧ ok a b d ∧ ok a c d) ↔
    (free a b c d 0 ∨ free a b c d 1 ∨ free a b c d 2) := by decide
theorem twoFail : ok 0 0 1 ∧ ok 0 0 2 ∧ (∀ x : C, ¬ free 0 0 1 2 x) := by decide
theorem edge : ∀ x y : C, x ≠ 0 → x ≠ 1 → y ≠ 0 → y ≠ 1 → x = y := by decide
-- a low (degree 0 or 1), b degree 2, c higher, e edges, p degree-2 pairs
theorem count (a b c e p : Nat) (hs : 10*e ≤ 11*(a+b+c))
    (hd : 2*b + 3*c ≤ 2*e)
    (hp : 2*b ≤ 2*p + (2*e - 2*b)) :
    a+b+c ≤ 12*(a+p) := by omega
theorem dense (b c e : Nat) (hd : 2*b + 3*c ≤ 2*e)
    (hp : 4*b ≤ 2*e) : 6*(b+c) ≤ 5*e := by omega
#print axioms three
#print axioms twoFail
#print axioms edge
#print axioms count
#print axioms dense
end Quartic
