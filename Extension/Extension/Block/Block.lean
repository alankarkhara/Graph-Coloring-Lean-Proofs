import Std
namespace Block
abbrev C := Fin 3
inductive Branch where
 | tip : C → Branch
 | fork : C → Branch → Branch → Branch
def label : Branch → C
 | .tip a => a
 | .fork a _ _ => a
abbrev rainbow (a b c : C) := a ≠ b ∧ a ≠ c ∧ b ≠ c
def good : Branch → Prop
 | .tip _ => True
 | .fork a l r => rainbow a (label l) (label r) ∧ good l ∧ good r
def fits : Branch → C → Prop
 | .tip a, x => x ≠ a
 | .fork _ l r, x => ∃ y, y ≠ x ∧ fits l y ∧ fits r y
theorem forced : ∀ a b c y : C, rainbow a b c → y ≠ b → y ≠ c → y = a := by decide
theorem branches (t : Branch) (h : good t) (x : C) : fits t x ↔ x ≠ label t := by
 induction t generalizing x with
 | tip a => exact Iff.rfl
 | fork a l r il ir =>
   obtain ⟨hr,hl,ht⟩ := h
   constructor
   · rintro ⟨y,hy,h1,h2⟩
     have e := forced a _ _ y hr ((il hl y).mp h1) ((ir ht y).mp h2)
     exact fun eq => hy (e.trans eq.symm)
   · intro ne
     exact ⟨a,Ne.symm ne,(il hl a).mpr hr.1,(ir ht a).mpr hr.2.1⟩
theorem blocked (l m r : Branch) (hl : good l) (hm : good m) (hr : good r)
    (h : rainbow (label l) (label m) (label r)) :
    ¬ ∃ x, fits l x ∧ fits m x ∧ fits r x := by
  rintro ⟨x,a,b,c⟩
  exact (branches l hl x).mp a (forced _ _ _ x h ((branches m hm x).mp b) ((branches r hr x).mp c))
theorem growth (n e b q : Nat) (h : 3*n = 2*e+b) (he : 3*e ≤ 4*n)
    (hq : b ≤ 3*q) : 10*n ≤ 9*(n+q) := by omega
#print axioms branches
#print axioms blocked
#print axioms growth
end Block
