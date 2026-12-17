import Std
namespace Palette
abbrev C := Fin 3
def paint (a : Bool) (s : Bool) : C := if s then 2 else if a then 1 else 0
theorem edge : ∀ a b s t : Bool,
    paint a s ≠ paint b t ↔ (¬ (s = true ∧ t = true)) ∧
    (a = b → s = true ∨ t = true) := by decide
theorem criterion {V : Type} (E : V → V → Prop) (m : V → Bool) :
    (∃ s : V → Bool, ∀ u v, E u v → paint (m u) (s u) ≠ paint (m v) (s v)) ↔
    (∃ s : V → Bool, (∀ u v, E u v → ¬ (s u = true ∧ s v = true)) ∧
      (∀ u v, E u v → m u = m v → s u = true ∨ s v = true)) := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨s,fun u v e => ((edge _ _ _ _).mp (h u v e)).1,
      fun u v e => ((edge _ _ _ _).mp (h u v e)).2⟩
  · rintro ⟨s,h,k⟩
    exact ⟨s,fun u v e => (edge _ _ _ _).mpr ⟨h u v e,k u v e⟩⟩
theorem forced : ∀ a b c d : C, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide
theorem periodic (f : Nat → C) (h : ∀ i, f i ≠ f (i+1)) (k : ∀ i, f i ≠ f (i+2)) :
    ∀ i, f i = f (i+3) := by
  intro i
  exact forced _ _ _ _ (h (i+1)) (h i) (k i) (k (i+1)).symm (h (i+2)).symm
theorem repairs (a b c d e f n : Nat) (h : a+b+c+d+e+f = n) :
    3*(min (min (min (a+d) (a+f)) (min (c+b) (c+f))) (min (e+b) (e+d))) ≤ n := by omega
theorem tight (a b c d e f n : Nat) (h : a+b+c+d+e+f = n)
   (ha : n ≤ 3*(a+d)) (hb : n ≤ 3*(a+f)) (hc : n ≤ 3*(c+b))
   (hd : n ≤ 3*(c+f)) (he : n ≤ 3*(e+b)) (hf : n ≤ 3*(e+d)) :
   a=c ∧ c=e ∧ b=d ∧ d=f := by omega
theorem cut (x y z : Nat) (a : y ≤ 2*x) (b : y ≤ 2*z) :
    2*(x+y) ≤ 3*(x+z) ∧ (2*(x+y) = 3*(x+z) → x=z ∧ y=x+z) := by omega
#print axioms criterion
#print axioms periodic
#print axioms repairs
#print axioms tight
#print axioms cut
end Palette
