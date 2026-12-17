import Census
namespace Census
open Classical Transfer Width Minimal
variable {V C P : Type} {E : V → V → Prop} {F D : V → Prop}
theorem plusPoint (u : Universe V) (p : V → Prop) (x : V) (h : ¬p x) :
 card u (fun v => p v ∨ v=x)=card u p+1 := by
 have a := single (P:=fun v => p v ∨ v=x) (Q:=p) u.nd x (fun _ t => t)
 have b := strict (Q:=fun v => p v ∨ v=x) (u.all x) (fun _ t => Or.inl t) h (Or.inr rfl)
 exact Nat.le_antisymm a b
theorem exitEdge (c : Conn E F) (sub : ∀ v,D v → F v) (ne : ∃ v,D v)
 (out : ∃ v,F v ∧ ¬D v) : ∃ x y, F x ∧ ¬D x ∧ D y ∧ E y x := by
 obtain ⟨a,da⟩ := ne
 obtain ⟨b,fb,no⟩ := out
 apply byContradiction;intro h
 have w := c _ _ (sub a da) fb
 apply no
 clear no fb
 induction w with
 | refl => exact da
 | @edge y x _ e fx ih =>
   exact byContradiction fun nx => h ⟨x,y,fx,nx,ih,e⟩
theorem build (u : Universe V) (T : Tree E) (c : Conn E F) (ne : ∃ v,F v)
 (R : (V → Prop) → Prop) (start : ∀ x,F x → R (fun v => v=x))
 (grow : ∀ D, (∀ v,D v → F v) → Conn E D → R D → ∀ x y,F x → ¬D x → D y → E x y →
    R (fun v => D v ∨ v=x)) : R F := by
 let S := fun n => ∃ D, (∀ v,D v → F v) ∧ Conn E D ∧ (∃ v,D v) ∧ R D ∧ card u D=n
 obtain ⟨a,fa⟩ := ne
 have w : S (card u (fun v => v=a)) := by
   refine ⟨fun v => v=a,fun v e => e.symm ▸ fa,?_,⟨a,rfl⟩,start a fa,rfl⟩
   rintro x y rfl rfl; exact .refl rfl
 have bd (D : V → Prop) : card u D≤u.xs.length := List.length_filter_le _ _
 obtain ⟨_,⟨D,sub,k,d,r,rfl⟩,top⟩ := Extremal.boundedMax S u.xs.length ⟨_,bd _,w⟩
 by_cases more : ∃ v,F v ∧ ¬D v
 · obtain ⟨x,y,fx,nx,dy,e⟩ := exitEdge c sub d more
   have ed := T.sym _ _ e
   have t := top _ (bd (fun v => D v ∨ v=x)) ⟨_,fun v h => h.elim (sub v) (fun z => z.symm ▸ fx),
     growConn T k _ _ dy ed,⟨x,.inr rfl⟩,grow D sub k r x y fx nx dy ed,rfl⟩
   rw [plusPoint u D x nx] at t;omega
 have eq : D=F := funext fun v => propext ⟨sub v,fun f => byContradiction fun g => more ⟨v,f,g⟩⟩
 exact eq ▸ r
def arcs (E : V → V → Prop) (F : V → Prop) (p : V × V) := F p.1 ∧ F p.2 ∧ E p.1 p.2
theorem degreeSum (u : Universe V) (T : Tree E) (c : Conn E F) (ne : ∃ v,F v) :
 card (grid u u) (arcs E F) + 2 = 2*card u F := by
 apply build u T c ne (fun D => card (grid u u) (arcs E D)+2=2*card u D)
 · intro x _
   have z : card (grid u u) (arcs E (fun v => v=x))=0 := by
     apply empty; rintro ⟨a,b⟩;simp only [arcs];rintro ⟨rfl,rfl,e⟩;exact T.loop _ e
   rw [z,unique (p:=fun v => v=x) u x rfl (fun _ h => h)]
 intro D _ co ih x y _ nx dy e
 have a := T.sym _ _ e
 have eq : arcs E (fun v => D v ∨ v=x) =
     fun p => (arcs E D p ∨ p=(x,y)) ∨ p=(y,x) := by
   funext p; obtain ⟨i,j⟩ := p
   apply propext
   simp only [arcs,Prod.mk.injEq]
   constructor
   · rintro ⟨h|rfl,g|rfl,t⟩
     · exact .inl (.inl ⟨h,g,t⟩)
     · exact .inr ⟨edgeOnly T co _ _ _ nx h dy (T.sym _ _ t) e,rfl⟩
     · exact .inl (.inr ⟨rfl,edgeOnly T co _ _ _ nx g dy t e⟩)
     exact False.elim (T.loop _ t)
   rintro ((⟨h,g,t⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)
   · exact ⟨.inl h,.inl g,t⟩
   · exact ⟨.inr rfl,.inl dy,e⟩
   exact ⟨.inl dy,.inr rfl,a⟩
 have na : ¬arcs E D (x,y) := fun h => nx h.1
 have nb : ¬(arcs E D (y,x) ∨ (y,x)=(x,y)) := by
   rintro (h|h)
   · exact nx h.2.1
   have g : y=x := congrArg Prod.fst h
   exact nx (g ▸ dy)
 rw [eq,plusPoint _ (fun p => arcs E D p ∨ p=(x,y)) (y,x) nb,plusPoint _ (arcs E D) (x,y) na,plusPoint _ D x nx]
 omega
variable {L : V → C → Prop}
theorem inhabitedCore (a : C) (h : Crit E F L) : ∃ v,F v := by
 apply byContradiction;intro n
 exact h.bad ⟨fun _ => a,fun v f => False.elim (n ⟨v,f⟩),fun v _ f => False.elim (n ⟨v,f⟩)⟩
theorem localDegree (u : Universe V) (w : Universe C) (T : Tree E) (a : C)
 (h : Crit E F L) (x : V) (fx : F x) :
 deg u.xs E F x=card w (L x) := by
 obtain ⟨f,i,s,_⟩ := force T h ⟨x,fx⟩ a
 let g := fun v : Subtype (fun v => E x v ∧ F v) =>
   f ⟨⟨v.val,v.property.2⟩,v.property.1⟩
 have z (c : Subtype (L x)) : ∃ v,g v=c := by
   obtain ⟨v,e⟩ := s c
   exact ⟨⟨v.val.val,v.property,v.val.property⟩,e⟩
 apply Nat.le_antisymm
 · apply compare u w g
   intro v t e
   exact Subtype.ext (congrArg (fun b => b.val.val) (i _ _ e))
 exact compare w u (fun c => choose (z c)) (fun c d e =>
   (choose_spec (z c)).symm.trans ((congrArg g e).trans (choose_spec (z d))))
theorem criticalCount (u : Universe V) (w : Universe C) (T : Tree E) (a : C)
 (q : 2≤w.xs.length) (h : Crit E F L) :
 card (grid u w) (tokens F L)=(w.xs.length-2)*card u F+2 := by
 have d := degreeSum u T (conn T h) (inhabitedCore a h)
 have sum : card (grid u w) (tokens F L)+card (grid u u) (arcs E F)=w.xs.length*card u F := by
   rw [pairCount,pairCount]
   change _=w.xs.length*number u.xs F
   generalize u.xs=xs
   induction xs with
   | nil => simp [mass,number]
   | cons x xs ih =>
     rw [mass,mass,step,Nat.mul_add]
     have line : card w (fun y => tokens F L (x,y)) + card u (fun y => arcs E F (x,y)) =
         w.xs.length * (if F x then 1 else 0) := by
       by_cases fx : F x
       · simp only [tokens,arcs,fx,true_and,if_true,Nat.mul_one]
         have t := localDegree u w T a h x fx
         change card u (fun v => E x v ∧ F v)=_ at t
         rw [show (fun y => F y ∧ E x y)=(fun y => E x y ∧ F y) by funext;exact propext and_comm,t,Nat.add_comm]
         exact compl w _
       rw [empty w (p:=fun y => tokens F L (x,y)) (fun _ t => fx t.1),
          empty u (p:=fun y => arcs E F (x,y)) (fun _ t => fx t.1),if_neg fx,Nat.mul_zero]
     omega
 have e : w.xs.length*card u F=(w.xs.length-2)*card u F+2*card u F := by
   rw [←Nat.add_mul,Nat.sub_add_cancel q]
 omega
end Census
