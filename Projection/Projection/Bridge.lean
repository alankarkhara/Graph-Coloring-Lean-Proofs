import General
import Address
namespace General
open Census Width Transfer Extremal Classical
open Slots (Addr Link below stepBelow short addressTree ends concat flip dedup restrict)
variable {arity : Nat}
def mem : Host arity → Addr → Addr → Prop
 | .nil,_,_ => False
 | .node t,r,v => v=r ∨ ∃ i,i<arity+1 ∧ mem (t i) (i::r) v
theorem under (t : Host arity) (r v : Addr) (h : mem t r v) : below r v ∧ mem t r r := by
 induction t generalizing r with
 | nil => contradiction
 | node t ih =>
   refine ⟨?_,.inl rfl⟩
   rcases h with e|⟨i,_,a⟩
   · exact ⟨[],e⟩
   obtain ⟨l,rfl⟩ := (ih i _ a).1
   exact ⟨l++[i],by simp⟩
theorem diff {r v : Addr} {i : Nat} (h : below (i::r) v) : v≠r := by
 obtain ⟨l,rfl⟩ := h
 intro e;have := congrArg List.length e;simp at this;omega
theorem same {r v : Addr} {i j : Nat} (a : below (i::r) v) (b : below (j::r) v) : i=j := by
 obtain ⟨l,rfl⟩ := a
 obtain ⟨m,e⟩ := b
 have := congrArg List.length e
 simp only [List.length_append,List.length_cons] at this
 exact (List.cons.inj (List.append_inj_right e (by omega))).1
theorem route (t : Host arity) (r v : Addr) (h : mem t r v) :
 Width.Walk Link (mem t r) r v := by
 induction t generalizing r v with
 | nil => contradiction
 | node t ih =>
   rcases h with e|⟨i,l,a⟩
   · subst v;exact .refl (.inl rfl)
   have w := ih i _ _ a
   clear a
   induction w with
   | refl k => exact .edge (.refl (.inl rfl)) (.inr ⟨i,rfl⟩) (.inr ⟨i,l,k⟩)
   | edge _ e k g => exact .edge g e (.inr ⟨i,l,k⟩)
theorem finite (t : Host arity) (r : Addr) : ∃ l : List Addr,∀ v,mem t r v → v∈l := by
 induction t generalizing r with
 | nil => exact ⟨[],fun _ h => False.elim h⟩
 | node t ih =>
   let L := fun i => choose (ih i (i::r))
   refine ⟨r::((List.range (arity+1)).bind L),?_⟩
   rintro v (e|⟨i,h,a⟩)
   · exact List.mem_cons.mpr (.inl e)
   apply List.mem_cons_of_mem
   exact List.mem_bind.mpr ⟨i,List.mem_range.mpr h,choose_spec (ih i (i::r)) v a⟩
inductive Model {V : Type} (E : V → V → Prop) : (V → Prop) → V → Host arity → Prop where
 | nil {D r} (h : ∀ v,¬D v) : Model E D r .nil
 | node {D r c S t} (f : Fan arity E D r c S) (k : ∀ i,i<arity+1 → Model E (S i) (c i) (t i)) :
     Model E D r (.node t)

variable {F : Addr → Prop}
def set (F : Addr → Prop) (t : Host arity) (r : Addr) (x : Subtype F) := mem t r x.val
theorem model (t : Host arity) (r : Subtype F) (s : ∀ v,mem t r.val v → F v) :
 Model (subE Link F) (set F t r.val) r t := by
 induction t generalizing r with
 | nil => exact .nil (fun _ => id)
 | node t ih =>
   let S := fun i => set F (t i) (i::r.val)
   let c := fun i => if h : F (i::r.val) then (⟨i::r.val,h⟩ : Subtype F) else r
   have sub (i) (l : i<arity+1) (v) (a : mem (t i) (i::r.val) v) : F v :=
     s v (.inr ⟨i,l,a⟩)
   let B := fun i v => i<arity+1 ∧ S i v
   have val (i v) (a : B i v) : (c i).val=i::r.val := by
     simp only [c,dif_pos (sub i a.1 _ (under _ _ _ a.2).2)]
   have no (i v) (a : B i v) : v≠r := fun e =>
     diff (under _ _ _ a.2).1 (congrArg Subtype.val e)
   have sep (i j v) (a : B i v) (b : B j v) : i=j :=
     same (under _ _ _ a.2).1 (under _ _ _ b.2).1
   refine .node (c:=c) (S:=B) ⟨.inl rfl,?_,fun i v a => ⟨.inr ⟨i,a.1,a.2⟩,no i v a⟩,
     sep,?_,?_,?_⟩ ?_
   · rintro v (e|⟨i,l,a⟩)
     · exact .inl (Subtype.ext e)
     exact .inr ⟨i,l,l,a⟩
   · intro i v w a b
     have eq : B i=S i := funext fun _ => propext ⟨And.right,fun m => ⟨a.1,m⟩⟩
     rw [eq]
     exact restrict (sub i a.1) v w (concat (flip addressTree (route _ _ _ a.2)) (route _ _ _ b.2))
   · intro i v a
     refine ⟨⟨a.1,?_⟩,.inr ⟨i,val i v a⟩⟩
     change mem _ _ (c i).val
     rw [val i v a];exact (under _ _ _ a.2).2
   · intro i v w a b e
     rcases stepBelow (under _ _ _ a.2).1 e with g|⟨k,j,h⟩
     · rcases b with z|⟨j,l,m⟩
       · exact False.elim (diff g z)
       have eq := same g (under _ _ _ m).1
       subst j;exact .inl ⟨l,m⟩
     exact .inr ⟨Subtype.ext (List.cons.inj h).2.symm,Subtype.ext (k.trans (val i v a).symm)⟩
   intro i l
   by_cases h : F (i::r.val)
   · have eq : B i=set F (t i) (c i).val := by
       simp only [c,dif_pos h]
       exact funext fun _ => propext ⟨And.right,fun m => ⟨l,m⟩⟩
     rw [eq]
     apply ih
     simp only [c,dif_pos h];exact sub i l
   cases e : t i with
   | nil =>
     apply Model.nil
     intro v a
     have z : mem (t i) (i::r.val) v.val := a.2
     rw [e] at z;exact z
   | node g => exact False.elim (h (sub i l _ (by rw [e];exact .inl rfl)))
variable {V : Type} {E : V → V → Prop} {D B : V → Prop} {r : V} {c : Nat → V} {S : Nat → V → Prop}
theorem gap (u : Universe V) (f : Fan arity E D r c S) (h : deg u.xs E B r≤arity) :
 ∃ i,i<arity+1 ∧ ∀ v, ¬(B v ∧ S i v ∧ B (c i)) := by
 apply byContradiction
 intro no
 have g (i) (l : i<arity+1) : S i (c i) ∧ E r (c i) ∧ B (c i) := by
   apply byContradiction;intro a
   apply no;refine ⟨i,l,?_⟩
   rintro v ⟨_,t,b⟩
   exact a ⟨(f.base i v t).1,(f.base i v t).2,b⟩
 have ne (i j) (l : i<arity+1) (k : j<arity+1) (d : i≠j) : c i≠c j :=
   fun e => d (f.sep _ _ _ (g i l).1 (e.symm ▸ (g j k).1))

 obtain ⟨f,inj⟩ := (bound u (fun i => E r i ∧ B i) arity).mpr h
 have z := finLE (m:=arity+1) (n:=arity)
    (fun i => f ⟨c i.val,(g _ i.isLt).2⟩) (by
       intro i j e
       apply Fin.ext
       exact byContradiction fun d => ne i.val j.val i.isLt j.isLt d (congrArg Subtype.val (inj _ _ e)))
 omega
theorem within (T : Tree E) (f : Fan arity E D r c S) (s : ∀ v,B v → D v)
 {i : Nat} {a b : V} (sa : S i a) (w : Width.Walk E B a b) :
 (S i b ∧ Width.Walk E (fun v => B v ∧ S i v) a b) ∨
 (¬S i b ∧ B r ∧ Width.Walk E (fun v => B v ∧ S i v) a (c i)) := by
 induction w with
 | refl h => exact .inl ⟨sa,.refl ⟨h,sa⟩⟩
 | @edge v z w e m ih =>
   rcases ih with ⟨a1,k⟩|⟨a1,b1,k⟩
   · rcases f.boundary i v z a1 (s z m) e with p|⟨p,q⟩
     · exact .inl ⟨p,.edge k e ⟨m,p⟩⟩
     exact .inr ⟨fun d => (f.sub i z d).2 p,p ▸ m,q ▸ k⟩
   by_cases h : S i z
   · have eq := ((f.boundary i z v h (s v (ends w)) (T.sym _ _ e)).resolve_left a1).2
     exact .inl ⟨h,eq.symm ▸ k⟩
   exact .inr ⟨h,b1,k⟩

def Complete (u : Universe V) (E : V → V → Prop) (D : V → Prop) (r : V) (t : Host arity) :=
 size t=card u D ∧ (∀ v,D v → deg u.xs E D v≤arity+2) ∧ deg u.xs E D r≤arity+1 ∧
 ∀ B,Bounded u E (arity+2) B → (∀ v,B v → D v) →
 Inside t (card u B) ∧ (B r → deg u.xs E B r≤arity → Take t (card u B))

theorem complete (u : Universe V) (T : Tree E) {t : Host arity} (m : Model E D r t) :
 Complete u E D r t := by
 induction m with
 | @nil D r h =>
   refine ⟨(empty u h).symm,fun v a => False.elim (h v a),?_,?_⟩
   · have z : deg u.xs E D r=0 := empty u (fun v k => h v k.2);omega
   rintro B ⟨_,⟨v,a⟩,_⟩ s;exact False.elim (h v (s v a))
 | @node D r c S t f _ ih =>
   have eq : merge arity r S=D := by
     funext v;apply propext;refine ⟨?_,f.cover v⟩
     rintro (e|⟨i,_,a⟩)
     · exact e.symm ▸ f.root
     exact (f.sub i v a).1
   have cap : deg u.xs E D r≤arity+1 := by

     apply coverBound u (fun v => E r v ∧ D v) c (arity+1)
     rintro v ⟨e,d⟩
     rcases f.cover v d with h|⟨i,l,z⟩
     · subst v;exact False.elim (T.loop _ e)
     have g := ((f.boundary i v r z f.root (T.sym _ _ e)).resolve_left
       (fun k => (f.sub i r k).2 rfl)).2

     exact ⟨i,l,g⟩
   refine ⟨?_,?_,cap,?_⟩
   · have z := count u f (A:=S) (fun _ _ _ => id)
     rw [eq] at z

     rw [size,z];exact congrArg (fun n => 1+n) (totals (fun i l => (ih i l).1))
   · intro v d
     rcases f.cover v d with h|⟨i,l,z⟩
     · subst v;omega
     by_cases k : v=c i
     · subst v
       apply Nat.le_trans _ (Nat.add_le_add_right (ih i l).2.2.1 1)
       apply single u.nd r
       rintro w ⟨e,a⟩
       exact (f.boundary i _ w z a e).imp (fun b => ⟨e,b⟩) And.left
     apply Nat.le_trans _ ((ih i l).2.1 v z)
     exact mono (fun j a => ⟨a.1,(f.boundary i v j z a.2 a.1).resolve_right (fun b => k b.2)⟩)
   intro B b s
   by_cases br : B r
   · let A := fun i v => B v ∧ S i v
     have root (i v) (h : A i v) : A i (c i) :=
       ends ((within T f s h.2 (b.1 v r h.1 br)).resolve_left (fun a => (f.sub i r a.1).2 rfl)).2.2
     have kids (i) (l : i<arity+1) : Take (t i) (card u (A i)) := by
       by_cases a : ∃ v,A i v
       · obtain ⟨v,h⟩ := a
         have o := root i v h
         have z : deg u.xs E (A i) (c i)<deg u.xs E B (c i) :=
           strict (u.all r) (fun _ j => ⟨j.1,j.2.1⟩) (fun j => (f.sub i r j.2.2).2 rfl)
             ⟨T.sym _ _ (f.base i v h.2).2,br⟩
         have g := b.2.2 _ o.1
         have a1 : Bounded u E (arity+2) (A i) := by
           refine ⟨?_,⟨v,h⟩,fun j k => Nat.le_trans (mono (fun _ m => ⟨m.1,m.2.1⟩)) (b.2.2 j k.1)⟩
           intro x y a d
           exact ((within T f s a.2 (b.1 x y a.1 d.1)).resolve_right (fun j => j.1 d.2)).2
         exact ((ih i l).2.2.2 _ a1 (fun _ j => j.2)).2 o (by omega)
       rw [empty u (p:=A i) (fun w t => a ⟨w,t⟩)];exact .skip _
     have e : merge arity r A=B := by
       funext v;apply propext;constructor
       · rintro (j|⟨_,_,k⟩)
         · exact j.symm ▸ br
         exact k.1
       intro a
       rcases f.cover v (s v a) with j|⟨i,l,h⟩
       · exact .inl j
       exact .inr ⟨i,l,a,h⟩
     have z := count u f (A:=A) (fun _ _ _ j => j.2)
     rw [e] at z
     rw [z]
     refine ⟨.here _ kids,?_⟩
     intro _ h
     obtain ⟨i,l,a⟩ := gap u f h
     exact .join _ kids ⟨i,l,empty u (fun v j => a v ⟨j.1,j.2,(root i v j).1⟩)⟩
   obtain ⟨v,a⟩ := b.2.1
   obtain ⟨i,l,h⟩ := (f.cover v (s v a)).resolve_left (fun e => br (e ▸ a))
   have g : ∀ w,B w → S i w := fun w d =>
     ((within T f s h (b.1 v w a d)).resolve_right (fun k => br k.2.1)).1
   exact ⟨.down l ((ih i l).2.2.2 B b g).1,fun m => False.elim (br m)⟩

theorem reverseOrder {K n : Nat} (l : 1<n) (h : Encoded arity K n) : Peeled arity K n := by
 obtain ⟨t,w,rfl⟩ := h
 have start : mem t [0] [0] := by
   cases t with
   | nil => simp [size] at l
   | node => exact .inl rfl
 let A := mem t [0]
 let F := addLeaf A []
 have co : Conn Link A := fun a b g j =>
   concat (flip addressTree (route t _ a g)) (route t _ b j)
 have c : Conn Link F := growConn addressTree co [] [0] start (.inr ⟨0,rfl⟩)
 obtain ⟨xs,all⟩ := finite t [0]
 obtain ⟨ys,nd,g⟩ := dedup ([]::xs)
 have z : ∀ v,F v → v∈ys := by
   rintro v (a|e)
   · exact g v (List.mem_cons_of_mem _ (all v a))
   exact g v (List.mem_cons.mpr (.inl e))
 let u := slice ys nd F z
 let x : Subtype F := ⟨[],.inr rfl⟩
 let y : Subtype F := ⟨[0],.inl start⟩
 let D := set F t [0]
 have T := cutTree addressTree c
 have s : ∀ v,A v → F v := fun _ => Or.inl
 have p : Tip (subE Link F) D x y := by
   refine ⟨fun a b i j => restrict s a b (co _ _ i j),?_,start,.inr ⟨0,rfl⟩⟩
   intro a
   exact diff (r:=[]) (i:=0) (under t [0] [] a).1 rfl
 have m : Model (subE Link F) D y t := model t y s
 obtain ⟨e,cap,b,d⟩ := complete u T m
 refine ⟨_,u,_,D,x,y,T,p,?_,⟨p.core,⟨y,start⟩,cap,?_⟩,b,?_,by rw [e]⟩
 · funext v;apply propext;exact ⟨fun _ => v.property.imp id (fun k => Subtype.ext k),fun _ => trivial⟩
 · exact fun B a j => w.1 _ (d B a j).1
 exact fun B a j o k => w.2 _ ((d B a j).2 o k)

theorem equivalence {K n : Nat} (k : 1≤K) (l : 1<n) :
 Peeled arity K n ↔ Encoded arity K n := ⟨forwardOrder k,reverseOrder l⟩

end General
