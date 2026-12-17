import Slots
import Enumerate
namespace EnumTree
open Classical Census Width Minimal Transfer
variable {V C : Type} {E : V → V → Prop} {F D : V → Prop} {L : V → C → Prop} {x y : V}
def Good (E : V → V → Prop) (D : V → Prop) (L : V → C → Prop) :=
 Crit E D L ∧ ∀ v,¬D v → ∀ c,L v c
noncomputable def put (x y : V) (L : V → C → Prop) (a : C) :=
 fun v c => if v=x then c=a else L v c ∨ (v=y ∧ c=a)
theorem putCrit (T : Tree E) (co : Conn E D) (h : Crit E D L) (x y : V)
 (nx : ¬D x) (dy : D y) (e : E x y) (a : C) (na : ¬L y a) :
 Crit E (addLeaf D x) (put x y L a) := by
 let M := fun v c => if v=x then c=a else L v c ∨ (v=y ∧ c=a)
 have ne : y≠x := fun g => nx (g ▸ dy)
 have old (v) (d : D v) : v≠x := fun g => nx (g ▸ d)
 unfold put addLeaf;refine ⟨?_,?_⟩
 · rintro ⟨g,c,k⟩
   have hit : g x=a := by simpa [M] using c x (.inr rfl)
   apply h.bad
   refine ⟨g,?_,fun i j u v => k i j (.inl u) (.inl v)⟩
   intro v d
   have z := c v (.inl d)
   simp only [M,if_neg (old _ d)] at z
   rcases z with z|⟨rfl,z⟩
   · exact z
   exact False.elim (k _ _ (.inr rfl) (.inl d) e (hit.trans z.symm))
 intro v fv
 by_cases vx : v=x
 · subst v
   obtain ⟨g,z,c,k⟩ := repair T h y dy a na
   have sub (i) (p : (D i ∨ i=x) ∧ i≠x) := p.1.resolve_right p.2
   refine ⟨g,?_,fun i j u w => k i j (sub i u) (sub j w)⟩
   intro i p; simp only [M,if_neg p.2]
   by_cases iy : i=y
   · exact .inr ⟨iy,iy.symm ▸ z⟩
   exact .inl (c _ (sub _ p) iy)
 obtain ⟨g,c,k⟩ := h.del v (fv.resolve_right vx)
 let f := fun i => if i=x then a else g i
 have stay (i) (d : D i) : f i=g i := if_neg (old _ d)
 have edge (i) (d : D i) (n : i≠v) (adj : E x i) : f x≠f i := by
   rw [stay i d]
   have z := edgeOnly T co x i y nx d dy adj e
   subst i
   have l := c _ ⟨dy,n⟩
   rw [show f x=a by simp [f]]
   exact fun eq => na (eq.symm ▸ l)
 refine ⟨f,?_,?_⟩
 · rintro i ⟨d|rfl,n⟩
   · rw [stay i d];simp only [M,if_neg (old _ d)];exact .inl (c i ⟨d,n⟩)
   simp [M,f]
 rintro i j ⟨d|rfl,n⟩ ⟨b|rfl,m⟩ ij
 · rw [stay i d,stay j b]; exact k i j ⟨d,n⟩ ⟨b,m⟩ ij
 · exact Ne.symm (edge i d n (T.sym _ _ ij))
 · exact edge j b m ij
 exact False.elim (T.loop _ ij)

theorem invert (T : Tree E) (p : Tip E D x y) (a : C) {M : V → C → Prop}
 (h : Good E (addLeaf D x) M) :
 ∃ L,Good E D L ∧ ∃ b, ¬L y b ∧ put x y L b=M := by
 have dx : addLeaf D x x := .inr rfl
 have dy : addLeaf D x y := .inl p.root
 have ne : y≠x := fun e => p.fresh (e ▸ p.root)
 obtain ⟨f,c,k⟩ := h.1.del y dy
 let b := f x
 have mb : M x b := c x ⟨dx,Ne.symm ne⟩
 have my : M y b := by
   obtain ⟨_,_,_,t⟩ := force T h.1 ⟨y,dy⟩ a
   exact t f ⟨c,k⟩ x dx (T.sym _ _ p.edge)
 have only (z) (m : M x z) : z=b := by
   obtain ⟨j,_inj,sur,_⟩ := force T h.1 ⟨x,dx⟩ a
   obtain ⟨i,e⟩ := sur ⟨z,m⟩
   obtain ⟨l,g⟩ := sur ⟨b,mb⟩
   have one (v : Subtype (subE E (addLeaf D x) ⟨x,dx⟩)) : v.val.val=y := by
     have ev : E x v.val.val := v.property
     exact edgeOnly T p.core _ _ _ p.fresh
       (v.val.property.resolve_right (fun t => T.loop _ (t ▸ ev))) p.root ev p.edge
   have eq : i=l := Subtype.ext (Subtype.ext ((one i).trans (one l).symm))
   subst i;exact congrArg Subtype.val (e.symm.trans g)
 let L := fun v t => D v → M v t ∧ (v=y → t≠b)
 refine ⟨L,⟨⟨?_,?_⟩,fun _ n _ d => False.elim (n d)⟩,b,fun g => (g p.root).2 rfl rfl,?_⟩
 · rintro ⟨g,l,j⟩
   apply h.1.bad
   let t := fun v => if v=x then b else g v
   have old (v) (d : D v) : t v=g v := if_neg (fun (e : v=x) => p.fresh (e ▸ d))
   have edge (v) (d : D v) (e : E x v) : t v≠t x := by
     rw [old v d,show t x=b by simp [t]]
     exact (l v d d).2 (edgeOnly T p.core _ _ _ p.fresh d p.root e p.edge)
   refine ⟨t,?_,?_⟩
   · rintro v (d|rfl)
     · rw [old v d];exact (l v d d).1
     simpa [t] using mb
   rintro v w (d|rfl) (r|rfl) e
   · rw [old v d,old w r];exact j v w d r e
   · exact edge v d (T.sym _ _ e)
   · exact Ne.symm (edge w r e)
   exact False.elim (T.loop _ e)
 · intro v d
   obtain ⟨g,l,j⟩ := h.1.del v (.inl d)
   have m : addLeaf D x x ∧ x≠v := ⟨dx,fun e => p.fresh (e.symm ▸ d)⟩
   have eq := only _ (l x m)
   refine ⟨g,?_,fun i k u w => j i k ⟨.inl u.1,u.2⟩ ⟨.inl w.1,w.2⟩⟩
   intro i u _
   have r : addLeaf D x i ∧ i≠v := ⟨.inl u.1,u.2⟩
   exact ⟨l i r,fun e w => j i x r m (e.symm ▸ T.sym _ _ p.edge) (w.trans eq.symm)⟩
 funext v t;apply propext
 by_cases e : v=x
 · subst v;simp only [put,if_pos rfl];exact ⟨fun k => k.symm ▸ mb,only t⟩
 simp only [put,if_neg e,L]
 constructor
 · rintro (k|⟨rfl,rfl⟩)
   · by_cases d : D v
     · exact (k d).1
     exact h.2 v (fun r => e (r.resolve_left d)) t
   exact my
 intro k
 by_cases g : v=y ∧ t=b
 · exact .inr g
 exact .inl (fun _ => ⟨k,fun l r => g ⟨l,r⟩⟩)

theorem recover (p : Tip E D x y) {M : V → C → Prop} {a b : C}
 (h : Good E D L) (g : Good E D M) (l : ¬L y a) (m : ¬M y b)
 (e : put x y L a=put x y M b) : L=M ∧ a=b := by
 have eq : a=b := by
   have k : put x y M b x a := by rw [←e];simp [put]
   simpa [put] using k
 subst b;refine ⟨?_,rfl⟩
 funext v t;apply propext
 by_cases i : v=x
 · subst v;exact iff_of_true (h.2 _ p.fresh _) (g.2 _ p.fresh _)
 have z : put x y L a v t ↔ put x y M a v t := by rw [e]
 simp only [put,if_neg i] at z
 by_cases u : v=y ∧ t=a
 · obtain ⟨rfl,rfl⟩ := u;exact iff_of_false l m
 simpa [u] using z

theorem stepLists (u : Universe V) (w : Universe C) (T : Tree E) (p : Tip E D x y)
 (a : C) {n : Nat} (b : Amount (Good E D : (V → C → Prop) → Prop) n) :
 Amount (Good E (addLeaf D x) : (V → C → Prop) → Prop) (n*(w.xs.length-deg u.xs E D y)) := by
 apply fibres b (fun L M => ∃ t,¬L y t ∧ put x y L t=M)
 · intro L h
   have eq : w.xs.length-deg u.xs E D y=card w (fun t => ¬L y t) := by
     rw [localDegree u w T a h.1 y p.root];have := compl w (L y);omega
   rw [eq]
   apply mapCount (filtered w (fun t => ¬L y t)) (put x y L)
   · exact fun t k => ⟨t,k,rfl⟩
   · exact fun _ _ i j e => (recover p h h i j e).2
   exact fun _ t => t
 · rintro L M h g _ ⟨t,k,rfl⟩ ⟨b,j,e⟩
   exact (recover p g h j k e).1.symm
 intro M;constructor
 · exact invert T p a
 rintro ⟨L,h,t,k,rfl⟩
 refine ⟨putCrit T p.core h.1 x y p.fresh p.root p.edge t k,?_⟩
 intro v n c
 have l : v≠x := fun e => n (.inr e)
 simp only [put,if_neg l]
 exact .inl (h.2 v (fun e => n (.inl e)) c)

noncomputable def factor (u : Universe V) (E : V → V → Prop) (q : Nat)
 (r : V) (D : V → Prop) (v : V) :=
 if v=r then fall q (deg u.xs E D v) else fall (q-1) (deg u.xs E D v-1)

theorem degreePos (u : Universe V) (co : Conn E D) (T : Tree E)
 {r : V} (dr : D r) (dy : D y) (n : y≠r) : 0<deg u.xs E D y := by
 apply (pos u (fun i => E y i ∧ D i)).mpr
 have a := co r y dr dy
 cases a with
 | refl => exact False.elim (n rfl)
 | @edge i _ w e _ => exact ⟨i,T.sym _ _ e,Slots.ends w⟩

theorem listFormula (u : Universe V) (w : Universe C) (T : Tree E) (a : C)
 (co : Conn E F) (r : V) (fr : F r) :
 Amount (Good E F : (V → C → Prop) → Prop) (prod (factor u E w.xs.length r F) u.xs) := by
 apply grow u T co (D:=fun v => v=r) (by rintro i j rfl rfl;exact .refl rfl)
   ⟨r,rfl⟩ (fun _ e => e.symm ▸ fr)
   (fun A => Amount (Good E A : (V → C → Prop) → Prop) (prod (factor u E w.xs.length r A) u.xs))
 · have b (v : V) : deg u.xs E (fun i => i=r) v≤1 := by
     have z := unique u (p:=fun i => i=r) r rfl (fun _ m => m)
     rw [←z];exact mono (fun _ h => h.2)
   rw [oneProd]
   · apply unit _ (fun v _ => v≠r)
     · refine ⟨⟨?_,?_⟩,fun _ n _ => n⟩
       · rintro ⟨g,h,_⟩;exact h r rfl rfl
       rintro v rfl
       exact ⟨fun _ => a,fun _ h => h.2,fun _ _ h => False.elim (h.2 h.1)⟩
     intro L h;funext v t;apply propext
     refine ⟨?_,fun k => h.2 v k t⟩
     rintro k rfl
     exact h.1.bad ⟨fun _ => t,by rintro i rfl;exact k,by rintro i j rfl rfl e;exact False.elim (T.loop _ e)⟩
   intro v _
   unfold factor;split
   · subst v
     have z : deg u.xs E (fun i => i=r) r=0 := empty u (fun i k => T.loop r (k.2 ▸ k.1))
     rw [z];rfl
   rw [Nat.sub_eq_zero_of_le (b v)];rfl
 intro A s _ c ih x y _ n d e
 have p : Tip E A x y := ⟨c,n,d,e⟩
 let f := factor u E w.xs.length r
 have eq : prod (f (addLeaf A x)) u.xs =
     prod (f A) u.xs*(w.xs.length-deg u.xs E A y) := by
   apply replaceProd _ u.nd _ _ y _ (u.all y)
   · dsimp only [f,factor,addLeaf];unfold addLeaf
     rw [delta u n (T.sym _ _ e)]
     by_cases l : y=r
     · rw [if_pos l,if_pos l,fall]
     rw [if_neg l,if_neg l]
     have h := degreePos u c T (s r rfl) d l
     generalize deg u.xs E A y=k at *
     cases k with
     | zero => omega
     | succ k => simp only [Nat.succ_sub_one];rw [fall,show w.xs.length-1-k=w.xs.length-(k+1) by omega]
   intro v m
   by_cases va : A v
   · have z : deg u.xs E (addLeaf A x) v=deg u.xs E A v := by
       apply Nat.le_antisymm
       · apply mono
         rintro i ⟨k,t|rfl⟩
         · exact ⟨k,t⟩
         exact False.elim (m (edgeOnly T c _ _ _ n va d (T.sym _ _ k) e))
       exact mono (fun _ k => ⟨k.1,.inl k.2⟩)
     dsimp only [f,factor];rw [z]
   have l : v≠r := fun k => va (k.symm ▸ s r rfl)
   have b (B : V → Prop) (g : Conn E B) (nv : ¬B v) : deg u.xs E B v≤1 := by
     by_cases h : ∃ i,E v i ∧ B i
     · obtain ⟨i,k,t⟩ := h
       exact Nat.le_of_eq (unique u i ⟨k,t⟩ (fun j q => edgeOnly T g _ _ _ nv q.2 t q.1 k))
     have z : deg u.xs E B v=0 := empty u (fun i m => h ⟨i,m⟩)
     omega
   have z : deg u.xs E (addLeaf A x) v≤1 := by
     by_cases k : v=x
     · subst v
       apply Nat.le_trans _ (b A c va)
       apply mono
       rintro i ⟨j,t|rfl⟩
       · exact ⟨j,t⟩
       exact False.elim (T.loop _ j)
     exact b _ (growConn T c x y d e) (fun h => k (h.resolve_left va))
   dsimp only [f,factor];rw [if_neg l,if_neg l,Nat.sub_eq_zero_of_le z,Nat.sub_eq_zero_of_le (b A c va)]
 rw [eq];exact stepLists u w T p a ih
end EnumTree
