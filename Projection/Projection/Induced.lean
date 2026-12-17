import PrimeWord
namespace Census
open Width Classical Transfer Minimal
variable {V C P : Type} {E : V → V → Prop} {F : V → Prop}
noncomputable def pack (P : V → Prop) (x : V) : Option (Subtype P) :=
 if h : P x then some ⟨x,h⟩ else none
theorem packed (P : V → Prop) (x : V) (y : Subtype P) :
 pack P x=some y ↔ x=y.val := by
 unfold pack;split
 · simp [Subtype.ext_iff]
 rename_i h
 have n : x≠y.val := fun e => h (e.symm ▸ y.property)
 simp [n]
noncomputable def slice (xs : List V) (nd : xs.Nodup) (P : V → Prop)
 (a : ∀ x,P x → x∈xs) : Universe (Subtype P) where
 xs := xs.filterMap (pack P)
 all := fun x => List.mem_filterMap.mpr ⟨x.val,a _ x.property,(packed P _ x).mpr rfl⟩
 nd := by
   clear a
   induction xs with
   | nil => simp
   | cons x xs ih =>
     obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
     rw [List.filterMap_cons];split
     · exact ih d
     rename_i v e
     apply List.nodup_cons.mpr
     refine ⟨?_,ih d⟩
     intro h
     obtain ⟨y,m,l⟩ := List.mem_filterMap.mp h
     have g := ((packed P _ v).mp e).trans ((packed P _ v).mp l).symm
     exact ne (g.symm ▸ m)
noncomputable def cut (u : Universe V) (F : V → Prop) :=
 slice u.xs u.nd F (fun x _ => u.all x)
def liftSet (F : V → Prop) (B : Subtype F → Prop) (v : V) := ∃ h : F v,B ⟨v,h⟩
theorem lifted (u : Universe V) (F : V → Prop) (B : Subtype F → Prop) :
 card (cut u F) B=card u (liftSet F B) := by
 apply Nat.le_antisymm
 · apply compare _ _ (fun x => ⟨x.val.val,x.val.property,x.property⟩)
   intro i j e;exact Subtype.ext (Subtype.ext (congrArg (fun x : Subtype (liftSet F B) => x.val) e))
 let g : Subtype (liftSet F B) → Subtype B :=
   fun x => ⟨⟨x.val,choose x.property⟩,choose_spec x.property⟩
 exact compare _ _ g (fun i j e => Subtype.ext (congrArg (fun x => x.val.val) e))
theorem cutLength (u : Universe V) (F : V → Prop) :
 (cut u F).xs.length=card u F := by
 have := lifted u F (fun _ => True)
 have eq : liftSet F (fun _ => True)=F := by funext; simp [liftSet]
 rw [eq] at this
 have h : card (cut u F) (fun _ => True)=(cut u F).xs.length := by simp [card,number]
 exact h.symm.trans this
theorem cutDegree (u : Universe V) (E : V → V → Prop) (F : V → Prop)
 (B : Subtype F → Prop) (x : Subtype F) :
 deg (cut u F).xs (subE E F) B x=deg u.xs E (liftSet F B) x.val := by
 have g := lifted u F (fun v => subE E F x v ∧ B v)
 have eq : liftSet F (fun v => subE E F x v ∧ B v) =
    fun y => E x.val y ∧ liftSet F B y := by
   funext y;apply propext
   exact ⟨fun ⟨h,e,t⟩ => ⟨e,h,t⟩,fun ⟨e,h,t⟩ => ⟨h,e,t⟩⟩
 rw [eq] at g
 exact g
theorem cutTree (T : Tree E) (c : Conn E F) : Tree (subE E F) := by
 refine ⟨fun _ _ => T.sym _ _,fun _ => T.loop _,inheritTree T,?_⟩
 rintro S ⟨x,a⟩ ⟨y,b⟩
 have sub : ∀ v,liftSet F S v → F v := fun v g => g.choose
 have out : ¬liftSet F S y.val := by rintro ⟨_,h⟩; exact b h
 obtain ⟨i,j,fi,ni,⟨fj,s⟩,e⟩ := exitEdge c sub ⟨x.val,x.property,a⟩ ⟨y.val,y.property,out⟩
 exact ⟨⟨j,fj⟩,⟨i,fi⟩,s,fun h => ni ⟨fi,h⟩,e⟩
theorem liftConn {B : Subtype F → Prop} (c : Conn (subE E F) B) :
 Conn E (liftSet F B) := by
 rintro x y ⟨fx,a⟩ ⟨fy,b⟩
 have g (i j : Subtype F) (h : Walk (subE E F) B i j) :
     Walk E (liftSet F B) i.val j.val := by
   induction h with
   | refl k => exact .refl ⟨i.property,k⟩
   | @edge v z _ e f ih => exact .edge ih e ⟨z.property,f⟩
 exact g _ _ (c _ _ a b)
variable {u : Universe V} {q K : Nat}
theorem induced (T : Tree E) (f : Feasible u E q K F) :
 Tree (subE E F) ∧ Feasible (cut u F) (subE E F) q K (fun _ => True) := by
 have t := cutTree T f.1
 obtain ⟨v,h⟩ := f.2.1
 refine ⟨t,connected t,⟨⟨v,h⟩,trivial⟩,?_,?_⟩
 · intro x _
   have eq : liftSet F (fun _ => True)=F := by funext;simp [liftSet]
   rw [cutDegree,eq]
   exact f.2.2.1 _ x.property
 intro B b _
 rw [lifted]
 apply f.2.2.2 _ _ (fun _ z => z.choose)
 obtain ⟨i,k⟩ := b.2.1
 refine ⟨liftConn b.1,⟨i.val,i.property,k⟩,?_⟩
 rintro x ⟨fx,r⟩
 exact (cutDegree u E F B ⟨x,fx⟩) ▸ b.2.2 ⟨x,fx⟩ r
theorem numbered (u : Universe V) (D : V → Prop) (k : Nat) (f : Fin k → Subtype D)
 (inj : ∀ i j,f i=f j → i=j) (onto : ∀ x,∃ i,f i=x) : card u D=k := by
 obtain ⟨g,h,s⟩ := index u D
 apply Nat.le_antisymm
 · apply finLE (fun i => choose (onto (g i)))
   intro i j e;apply h
   exact (choose_spec (onto (g i))).symm.trans ((congrArg f e).trans (choose_spec (onto (g j))))
 apply finLE (fun i => choose (s (f i)))
 intro i j e;apply inj
 exact (choose_spec (s (f i))).symm.trans ((congrArg g e).trans (choose_spec (s (f j))))
theorem supplyPorts (u : Universe V) (p : V → Nat) (m : Nat) (l : ∀ i,p i≤m) :
 ∃ (P : Type) (z : Universe P) (loc : P → V), ports z loc=p := by
 let w := slice (List.range m) (List.nodup_range m) (fun i => i<m) (fun _ h => List.mem_range.mpr h)
 let R := fun t : V × Subtype (fun i => i<m) => t.2.val<p t.1
 let z := cut (grid u w) R
 let loc := fun x : Subtype R => x.val.1
 refine ⟨_,z,loc,?_⟩
 funext v
 let b := fun i : Fin (p v) => (⟨(v,⟨i.val,Nat.lt_of_lt_of_le i.isLt (l v)⟩),i.isLt⟩ : Subtype R)
 apply numbered z (fun t => loc t=v) (p v) (fun i => ⟨b i,rfl⟩)
 · intro i j e
   exact Fin.ext (congrArg (fun t : Subtype (fun t => loc t=v) => t.val.val.2.val) e)
 rintro ⟨⟨⟨v',i⟩,h⟩,e⟩
 change v'=v at e
 subst v'
 exact ⟨⟨i.val,h⟩,rfl⟩
theorem originalPorts (u : Universe V) (d : ∀ v,deg u.xs E (fun _ => True) v≤q) :
 ∃ (P : Type) (z : Universe P) (loc : P → V), Original u E q (ports z loc) := by
 obtain ⟨P,z,l,e⟩ := supplyPorts u (fun i => q+1-deg u.xs E (fun _ => True) i)
   (q+1) (fun _ => by dsimp only;omega)
 refine ⟨P,z,l,?_⟩
 rw [e];intro v;have := d v;dsimp only;omega
end Census
