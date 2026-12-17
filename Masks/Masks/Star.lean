import Std
namespace Star
variable {C : Type} [DecidableEq C]
-- Each port is an ordered pair of distinct colors.
abbrev Port (C : Type) := {p : C × C // p.1 ≠ p.2}
def accepts (w : Port C → C) : Prop :=
 ∃ (center : C) (leaf : C → C), (∀ i, leaf i ≠ center) ∧
   ∀ p, leaf p.val.1 ≠ w p
def base (p : Port C) := p.val.2
def change (a p : Port C) := if p = a then a.val.1 else base p
omit [DecidableEq C] in
theorem rejected : ¬ accepts (@base C) := by
 rintro ⟨c,f,h,k⟩
 exact k ⟨(c,f c),Ne.symm (h c)⟩ rfl
theorem restored (a : Port C) : accepts (change a) := by
 let i := a.val.1
 let j := a.val.2
 have ij : i ≠ j := a.property
 refine ⟨i,fun t => if t = i then j else t,?_,?_⟩
 · intro t
   dsimp only
   split
   · exact Ne.symm ij
   · assumption
 · intro p
   by_cases e : p = a
   · subst p
     simp [change,i,j,Ne.symm a.property]
   · unfold change
     rw [if_neg e]
     dsimp only
     split
     · intro k
       exact e (Subtype.ext (Prod.ext (by assumption) k.symm))
     · exact p.property
-- Descriptions allow arbitrary index sets and arbitrary predicates local to scopes.
def represents {I : Type} (S : I → Port C → Prop) (test : I → (Port C → C) → Prop) :=
 (∀ w, accepts w ↔ ∀ i, test i w) ∧
 ∀ i x y, (∀ p, S i p → x p = y p) → test i x → test i y
theorem fullScope {I : Type} (S : I → Port C → Prop) (test : I → (Port C → C) → Prop)
 (h : represents S test) : ∃ i, ∀ p, S i p := by
 apply Classical.byContradiction
 intro bad
 apply rejected (C := C)
 apply (h.1 base).mpr
 intro i
 have m : ∃ p, ¬ S i p := by
   apply Classical.byContradiction
   intro hn
   exact bad ⟨i, fun p => Classical.byContradiction fun np => hn ⟨p,np⟩⟩
 obtain ⟨a,ha⟩ := m
 apply h.2 i (change a) base _ ((h.1 _).mp (restored a) i)
 intro p hp
 unfold change
 rw [if_neg (show p ≠ a from fun e => ha (e ▸ hp))]
omit [DecidableEq C] in
theorem sufficient : represents (C := C) (fun (_ : Unit) _ => True) (fun _ => accepts) := by
 constructor
 · exact fun _ => ⟨fun h _ => h,fun h => h ()⟩
 · intro _ x y e h
   exact (funext fun p => e p trivial : x = y) ▸ h
#print axioms fullScope
#print axioms sufficient
end Star
