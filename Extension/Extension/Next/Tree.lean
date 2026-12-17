import Core
open Classical
namespace Core
variable {V : Type} {E : V → V → Prop}
def attach (E : V → V → Prop) (a : V) : Option V → Option V → Prop
 | none,none => False
 | some u,none => u = a
 | none,some v => v = a
 | some u,some v => E u v

theorem trivialTree : Geometry (fun (_ _ : Unit) => False) where
 symm := fun _ _ h => h
 collision := by intro f h; exact False.elim (h ())
 rooted := by
   intro r
   refine ⟨id,fun v n => False.elim (n (Subsingleton.elim _ _)), fun _ _ h => False.elim h⟩

theorem grow (T : Geometry E) (a : V) : Geometry (attach E a) where
 symm := by
   intro i j
   cases i <;> cases j <;> simp only [attach]
   all_goals first | exact fun h => h | exact T.symm _ _
 collision := by
   intro f adj
   have leaf : f none = some a := by
     have h := adj none
     cases e : f none <;> simp [e,attach] at h
     exact congrArg some h
   by_cases back : f (some a) = none
   · exact ⟨none,some a,leaf,back⟩
   have existsOld (x : V) : ∃ y, f (some x) = some y ∧ E x y := by
     have h := adj (some x)
     cases e : f (some x) with
     | none =>
       simp [e,attach] at h
       exact False.elim (back (h ▸ e))
     | some y => exact ⟨y,rfl,by simpa [e,attach] using h⟩
   let g := fun x => choose (existsOld x)
   obtain ⟨u,v,i,j⟩ := T.collision g (fun x => (choose_spec (existsOld x)).2)
   exact ⟨some u,some v,(choose_spec (existsOld u)).1.trans (congrArg some i),
      (choose_spec (existsOld v)).1.trans (congrArg some j)⟩
 rooted := by
   intro r
   cases r with
   | some b =>
     obtain ⟨g,adj,orient⟩ := T.rooted b
     let f := fun x : Option V => x.elim (some a) (fun v => some (g v))
     refine ⟨f,?_,?_⟩
     · intro v h
       cases v with
       | none => exact rfl
       | some v => exact adj v (fun e => h (congrArg some e))
     · intro u v h
       cases u <;> cases v <;> simp [attach,f] at h ⊢
       · exact h.symm
       · exact h.symm
       · simpa using orient _ _ h
   | none =>
     obtain ⟨g,adj,orient⟩ := T.rooted a
     let f := fun x : Option V => x.elim none (fun v => if v = a then none else some (g v))
     refine ⟨f,?_,?_⟩
     · intro v h
       cases v with
       | none => exact False.elim (h rfl)
       | some v =>
         by_cases e : v = a
         · simp [f,e,attach]
         · simpa [f,e,attach] using adj v e
     · intro u v h
       cases u <;> cases v <;> simp [attach,f] at h ⊢
       · simp [h]
       · simp [h]
       · rcases orient _ _ h with ⟨n,k,w⟩ | ⟨n,k,w⟩
         · left; simp [n,k]; split <;> simp_all
         · right; simp [n,k]; split <;> simp_all
#print axioms grow
end Core
