import Audit
namespace Branch
-- A is the list at a vertex. A branch may also offer colors outside A.
variable {I C : Type} (L : C → Prop) (offers : I → C → Prop)
def viable (s : I → Prop) :=
 ∃ a, L a ∧ ∀ i, s i → ∃ b, offers i b ∧ b ≠ a
theorem listDegree (live : ∀ i, ∃ b, offers i b)
 (blocked : ¬ viable L offers (fun _ => True))
 (minimal : ∀ i, viable L offers (fun j => j ≠ i)) :
 ∃ f : I → Subtype L, (∀ i b, offers i b → b = (f i).val) ∧
   (∀ i j, f i = f j → i = j) ∧ (∀ a, ∃ i, f i = a) := by
 let B := fun i (a : Subtype L) => ∀ b, offers i b → b = a.val
 have one : ∀ i a b, B i a → B i b → a = b := by
   intro i a b h k
   obtain ⟨c,d⟩ := live i
   exact Subtype.ext ((h c d).symm.trans (k c d))
 have cover : ∀ a, ∃ i, B i a := by
   intro a
   apply Classical.byContradiction
   intro n
   apply blocked
   refine ⟨a.val,a.property,?_⟩
   intro i _
   apply Classical.byContradiction
   intro h
   exact n ⟨i,fun b p => Classical.byContradiction fun e => h ⟨b,p,e⟩⟩
 have priv : ∀ i, ∃ a, B i a ∧ ∀ j, B j a → j = i := by
   intro i
   obtain ⟨a,h,k⟩ := minimal i
   have only : ∀ j, B j ⟨a,h⟩ → j = i := by
     intro j p
     apply Classical.byContradiction
     intro e
     obtain ⟨b,r,s⟩ := k j e
     exact s (p b r)
   obtain ⟨j,b⟩ := cover ⟨a,h⟩
   exact ⟨⟨a,h⟩, (only j b) ▸ b,only⟩
 exact Audit.essential B one cover priv
#print axioms listDegree
end Branch
