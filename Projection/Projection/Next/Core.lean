import Std
open Classical
namespace Core
variable {V C P : Type}
-- An orientation description of a nonempty tree, used only for the core.
structure Geometry (E : V → V → Prop) : Prop where
  symm : ∀ u v, E u v → E v u
  collision : ∀ f : V → V, (∀ v, E v (f v)) → ∃ u v, f u = v ∧ f v = u
  rooted : ∀ r : V, ∃ f : V → V, (∀ v, v ≠ r → E v (f v)) ∧
    ∀ u v, E u v → (u ≠ r ∧ f u = v ∧ (v ≠ r → f v ≠ u)) ∨ (v ≠ r ∧ f v = u ∧ (u ≠ r → f u ≠ v))
structure Labels (E : V → V → Prop) (l : V → V → C) : Prop where
  symm : ∀ u v, E u v → l u v = l v u
  distinct : ∀ u v w, E u v → E u w → l u v = l u w → v = w
def inside (E : V → V → Prop) (l : V → V → C) (v : V) (a : C) :=
  ∃ u, E v u ∧ l v u = a
def possible (E : V → V → Prop) (atV : P → V) (x : P → C) (S : P → Prop) :=
  ∃ g : V → C, (∀ u v, E u v → g u ≠ g v) ∧ ∀ p, S p → g (atV p) ≠ x p
variable {E : V → V → Prop} {l : V → V → C} {atV : P → V} {x : P → C}
theorem exact (T : Geometry E) (B : Labels E l)
 (outside : ∀ p, ¬ inside E l (atV p) (x p)) (S : P → Prop) :
 ¬ possible E atV x S ↔
 ∀ r a, ¬ inside E l r a → ∃ p, S p ∧ atV p = r ∧ x p = a := by
 
 constructor
 · intro bad r a miss
   apply Classical.byContradiction
   intro absent
   obtain ⟨f,adj,orient⟩ := T.rooted r
   let g := fun u => if u = r then a else l u (f u)
   have diff (u v : V) (edge : E u v) (ne : u ≠ r) (par : f u = v) (back : v ≠ r → f v ≠ u) : g u ≠ g v := by
     intro eq
     have e : l v u = g v := by
       rw [B.symm v u (T.symm _ _ edge), ← eq]
       simp [g,ne,par]
     by_cases vr : v = r
     · subst vr
       exact miss ⟨u,T.symm _ _ edge,by simpa [g] using e⟩
     · have vu : f v = u := (B.distinct v u (f v) (T.symm _ _ edge) (adj v vr)
           (by simpa [g,vr] using e)).symm
       exact back vr vu
   apply bad
   refine ⟨g,?_,?_⟩
   · intro u v h
     rcases orient u v h with ⟨n,z,b⟩|⟨n,z,b⟩
     · exact diff u v h n z b
     · exact Ne.symm (diff v u (T.symm _ _ h) n z b)
   · intro p hp eq
     by_cases e : atV p = r
     · exact absent ⟨p,hp,e,by simpa [g,e] using eq.symm⟩
     · exact outside p ⟨_,adj _ e,by simpa [g,e] using eq⟩
 · rintro cover ⟨g,proper,ok⟩
   have h (v : V) : inside E l v (g v) := by
     apply Classical.byContradiction
     intro miss
     obtain ⟨p,s,u,w⟩ := cover v (g v) miss
     exact ok p s (by rw [u,w])
   let f := fun v => Classical.choose (h v)
   have ht (v : V) : E v (f v) ∧ l v (f v) = g v := Classical.choose_spec (h v)
   obtain ⟨u,v,i,j⟩ := T.collision f (fun v => (ht v).1)
   have edge := (ht u).1
   rw [i] at edge
   exact proper u v edge (by rw [← (ht u).2, ← (ht v).2,i,j,B.symm u v edge])
#print axioms exact
end Core
