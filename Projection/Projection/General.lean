import Slots
namespace General
open Census Width Transfer Extremal Classical
variable {arity : Nat} {V : Type} {E : V → V → Prop} {D : V → Prop} {x y : V} {K : Nat}
def RootBudget (arity : Nat) (u : Universe V) (E : V → V → Prop) (D : V → Prop) (y : V) (K : Nat) :=
 ∀ A, Bounded u E (arity+2) A → (∀ v,A v → D v) → A y → deg u.xs E A y≤arity → 1+card u A≤K
theorem budget (u : Universe V) (T : Tree E) (p : Tip E D x y) :
 Feasible u E (arity+2) K (addLeaf D x) ↔
 Feasible u E (arity+2) K D ∧ deg u.xs E D y≤arity+1 ∧ RootBudget arity u E D y K := by
 have ext (A : V → Prop) (s : ∀ v,A v → D v) (ay : A y) :
     deg u.xs E (addLeaf A x) x=1 := by
   apply unique u y ⟨p.edge,.inl ay⟩
   rintro v ⟨e,h|rfl⟩
   · exact edgeOnly T p.core _ _ _ p.fresh (s v h) p.root e p.edge
   exact False.elim (T.loop _ e)
 have up (A : V → Prop) (s : ∀ v,A v → D v) (ay : A y) (m : Nat) (l : 1≤m)
     (d : ∀ v,A v → deg u.xs E A v≤m) (g : deg u.xs E A y<m) :
     ∀ v,addLeaf A x v → deg u.xs E (addLeaf A x) v≤m := by
   rintro v (h|rfl)
   · by_cases e : E v x
     · have z := edgeOnly T p.core _ _ _ p.fresh (s v h) p.root (T.sym _ _ e) p.edge
       subst v
       unfold addLeaf;rw [delta u (fun a => p.fresh (s x a)) e];exact g
     apply Nat.le_trans _ (d v h)
     apply mono
     rintro i ⟨a,b|rfl⟩
     · exact ⟨a,b⟩
     exact False.elim (e a)
   rw [ext A s ay];exact l
 constructor
 · rintro ⟨_,_,d,b⟩
   have g := d y (.inl p.root)
   unfold addLeaf at g
   rw [delta u p.fresh (T.sym _ _ p.edge)] at g
   refine ⟨⟨p.core,⟨y,p.root⟩,?_,fun A a s => b A a (fun v h => .inl (s v h))⟩,by omega,?_⟩
   · exact fun v h => Nat.le_trans (mono (fun i a => ⟨a.1,.inl a.2⟩)) (d v (.inl h))
   intro A a s ay z
   have r := b (addLeaf A x) ⟨growConn T a.1 x y ay p.edge,⟨x,.inr rfl⟩,
     up A s ay (arity+1) (by omega) a.2.2 (by omega)⟩ (fun v h => h.imp (s v) id)
   unfold addLeaf at r
   rw [plusPoint u A x (fun h => p.fresh (s x h))] at r
   omega
 · rintro ⟨f,g,b⟩
   refine ⟨growConn T p.core x y p.root p.edge,⟨x,.inr rfl⟩,
     up D (fun _ => id) p.root (arity+2) (by omega) f.2.2.1 (by omega),?_⟩
   intro B a s
   by_cases h : B x
   · let A := fun v => B v ∧ D v
     have n : ¬A x := fun t => p.fresh t.2
     have eq : B=addLeaf A x := by
       funext v;apply propext
       exact ⟨fun t => (s v t).imp (fun j => ⟨t,j⟩) id,
         fun t => t.elim And.left (fun e => e.symm ▸ h)⟩
     by_cases ne : ∃ v,A v
     · obtain ⟨v,t⟩ := ne
       have r := (splitWalk T p s t.2 (a.1 v x t.1 h)).resolve_left (fun m => p.fresh m.1)
       have ay : A y := by cases r.2 with
                            | refl k => exact k
                            | edge _ _ k => exact k
       have c : Conn E A := by
         intro i j hi hj
         exact ((splitWalk T p s hi.2 (a.1 i j hi.1 hj.1)).resolve_right
           (fun m => p.fresh (m.1 ▸ hj.2))).2
       have d := a.2.2 y ay.1
       rw [eq] at d ⊢
       unfold addLeaf at d ⊢
       rw [delta u n (T.sym _ _ p.edge)] at d
       rw [plusPoint u A x n,Nat.add_comm]
       apply b A ⟨c,⟨y,ay⟩,?_⟩ (fun _ j => j.2) ay (by omega)
       exact fun i j => Nat.le_trans (mono (fun k m => ⟨m.1,m.2.1⟩)) (a.2.2 i j.1)
     have z := empty u (p:=A) (fun v m => ne ⟨v,m⟩)
     rw [eq];unfold addLeaf;rw [plusPoint u A x n,z]
     have o := f.2.2.2 (fun v => v=y) ⟨by rintro i j rfl rfl;exact .refl rfl,⟨y,rfl⟩,by
       rintro i rfl
       have e : deg u.xs E (fun v => v=i) i=0 := empty u (fun j t => T.loop i (t.2 ▸ t.1))
       omega⟩ (fun i e => e.symm ▸ p.root)
     rw [unique u (p:=fun v => v=y) y rfl (fun _ m => m)] at o
     exact o
   exact f.2.2.2 B a (fun i t => (s i t).resolve_right (fun e => h (e ▸ t)))

def Peeled (arity : Nat) (K n : Nat) :=
 ∃ (V : Type) (u : Universe V) (E : V → V → Prop) (D : V → Prop) (x y : V),
 Tree E ∧ Tip E D x y ∧ (fun _ => True)=addLeaf D x ∧
 Feasible u E (arity+2) K D ∧ deg u.xs E D y≤arity+1 ∧ RootBudget arity u E D y K ∧ 1+card u D=n

theorem candidate {n : Nat} (h : 1<n) : Candidate (arity+2) K n ↔ Peeled arity K n := by
 constructor
 · rintro ⟨V,u,E,T,f,rfl⟩
   have z : card u (fun _ => True)=u.xs.length := by simp [card,number]
   rcases peel u T f.1 f.2.1 with ⟨x,e⟩|⟨A,x,y,p,e⟩
   · rw [e,unique u (p:=fun v => v=x) x rfl (fun _ t => t)] at z
     omega
   rw [e] at f z
   obtain ⟨d,g,b⟩ := (budget (arity:=arity) u T p).mp f
   refine ⟨V,u,E,A,x,y,T,p,e,d,g,b,?_⟩
   unfold addLeaf at z
   rw [plusPoint u A x p.fresh] at z
   omega
 rintro ⟨V,u,E,A,x,y,T,p,e,d,g,b,rfl⟩
 refine ⟨V,u,E,T,e.symm ▸ (budget (arity:=arity) u T p).mpr ⟨d,g,b⟩,?_⟩
 have z : card u (fun _ => True)=u.xs.length := by simp [card,number]
 rw [e] at z
 unfold addLeaf at z
 rw [plusPoint u A x p.fresh] at z
 omega

open Extremal
def Encoded (arity : Nat) (K n : Nat) := ∃ t : Host arity, Whole K t ∧ 1+size t=n

theorem coverBound (u : Universe V) (P : V → Prop) (c : Nat → V) (m : Nat)
 (h : ∀ v,P v → ∃ i,i<m ∧ v=c i) : card u P≤m := by
 let g := fun v : Subtype P => h v.val v.property
 apply (bound u P m).mp
 refine ⟨fun v => ⟨choose (g v),(choose_spec (g v)).1⟩,?_⟩
 intro a b e
 exact Subtype.ext ((choose_spec (g a)).2.trans
   ((congrArg c (congrArg Fin.val e)).trans (choose_spec (g b)).2.symm))
theorem totals {x y : Nat → Nat} {m : Nat} (h : ∀ i,i<m → x i=y i) :
 total x m=total y m := Nat.le_antisymm (monotone (fun i a => Nat.le_of_eq (h i a)))
    (monotone (fun i a => Nat.le_of_eq (h i a).symm))
variable {r : V}
open Slots (concat ends flip)
structure Fan (arity : Nat) (E : V → V → Prop) (D : V → Prop) (r : V)
 (c : Nat → V) (S : Nat → V → Prop) : Prop where
 root : D r
 cover : ∀ v,D v → v=r ∨ ∃ i,i<arity+1 ∧ S i v
 sub : ∀ i v,S i v → D v ∧ v≠r
 sep : ∀ i j v,S i v → S j v → i=j
 conn : ∀ i, Conn E (S i)
 base : ∀ i v,S i v → S i (c i) ∧ E r (c i)
 boundary : ∀ i v w,S i v → D w → E v w → S i w ∨ (w=r ∧ v=c i)
theorem partition (u : Universe V) (T : Tree E) (d : Conn E D) (dr : D r)
 (h : deg u.xs E D r≤arity+1) : ∃ c S,Fan arity E D r c S := by
 let N := fun v => E r v ∧ D v
 let n := card u N
 have hn : n≤arity+1 := h
 obtain ⟨f,inj,sur⟩ := index u N
 let c := fun i => if a : i<n then (f ⟨i,a⟩).val else r
 have ok (i) (a : i<n) : N (c i) := by simp only [c,dif_pos a];exact (f ⟨i,a⟩).property
 let A := fun v => D v ∧ v≠r
 let S := fun i v => i<n ∧ Width.Walk E A (c i) v
 have core (i) (a : i<n) : A (c i) :=
   ⟨(ok i a).2,fun e => T.loop r (e ▸ (ok i a).1)⟩
 have co (i) : Conn E (S i) := by
   have go (v) (p : S i v) : Width.Walk E (S i) (c i) v := by
     obtain ⟨a,w⟩ := p
     induction w with
     | refl k => exact .refl ⟨a,.refl k⟩
     | edge w e k ih => exact .edge ih e ⟨a,.edge w e k⟩
   exact fun v w a b => concat (flip T (go v a)) (go w b)
 have only (i v) (a : S i v) (e : E r v) : v=c i :=
   edgeOnly T (co i) r v (c i) (fun p => (ends p.2).2 rfl) a
     ⟨a.1,.refl (core i a.1)⟩ e (ok i a.1).1
 refine ⟨c,S,dr,?_,fun _ _ p => (ends (D:=A) p.2),?_,co,
   fun i _ a => ⟨⟨a.1,.refl (core i a.1)⟩,(ok i a.1).1⟩,?_⟩
 · intro v dv
   have w := d r v dr dv
   clear dv
   induction w with
   | refl => exact .inl rfl
   | @edge a b _ e db ih =>
     by_cases z : b=r
     · exact .inl z
     right
     rcases ih with g|⟨i,l,p⟩
     · subst a
       obtain ⟨i,k⟩ := sur ⟨b,e,db⟩
       have t : c i.val=b := by simp only [c,dif_pos (show i.val<n from i.isLt)];exact congrArg Subtype.val k
       exact ⟨i.val,Nat.lt_of_lt_of_le i.isLt hn,i.isLt,by rw [t];exact .refl ⟨db,z⟩⟩
     exact ⟨i,l,p.1,.edge p.2 e ⟨db,z⟩⟩
 · intro i j v a b
   have eq := only i (c j) ⟨a.1,concat a.2 (flip T b.2)⟩ (ok j b.1).1
   simp only [c,dif_pos a.1,dif_pos b.1] at eq
   exact congrArg Fin.val (inj ⟨i,a.1⟩ ⟨j,b.1⟩ (Subtype.ext eq.symm))
 intro i v w a dw e
 by_cases z : w=r
 · subst w;exact .inr ⟨rfl,only i v a (T.sym _ _ e)⟩
 exact .inl ⟨a.1,.edge a.2 e ⟨dw,z⟩⟩
variable {c : Nat → V} {S A : Nat → V → Prop}
def merge (arity : Nat) (r : V) (A : Nat → V → Prop) (v : V) := v=r ∨ ∃ i,i<arity+1 ∧ A i v
theorem count (u : Universe V) (f : Fan arity E D r c S)
 (s : ∀ i,i<arity+1 → ∀ v,A i v → S i v) :
 card u (merge arity r A)=1+total (fun i => card u (A i)) (arity+1) := by
 let U := fun n v => ∃ i,i<n ∧ A i v
 have z (n : Nat) (h : n≤arity+1) : card u (U n)=total (fun i => card u (A i)) n := by
   induction n with
   | zero => exact empty u (fun _ a => by obtain ⟨_,l,_⟩ := a;omega)
   | succ n ih =>
     rw [total,←ih (by omega)]
     change number u.xs _=number u.xs _+number u.xs _
     generalize u.xs=xs
     induction xs with
     | nil => rfl
     | cons v xs g =>
       have e : U (n+1) v ↔ U n v ∨ A n v := by
         constructor
         · rintro ⟨i,l,t⟩
           by_cases k : i=n
           · subst i;exact .inr t
           exact .inl ⟨i,by omega,t⟩
         rintro (⟨i,l,t⟩|t)
         · exact ⟨i,by omega,t⟩
         exact ⟨n,by omega,t⟩
       have no : U n v → A n v → False := by
         rintro ⟨i,l,t⟩ a
         have := f.sep i n v (s i (by omega) v t) (s n h v a);omega
       rw [step,step,step,g]
       by_cases a : U n v <;> by_cases b : A n v
       · exact False.elim (no a b)
       · rw [if_pos (e.mpr (.inl a)),if_pos a,if_neg b];omega
       · rw [if_pos (e.mpr (.inr b)),if_neg a,if_pos b];omega
       · rw [if_neg (fun k => (e.mp k).elim a b),if_neg a,if_neg b];omega
 have eq : merge arity r A=fun v => U (arity+1) v ∨ v=r := funext fun _ => propext or_comm
 rw [eq,plusPoint,z (arity+1) (by omega),Nat.add_comm]
 rintro ⟨i,l,t⟩
 exact (f.sub _ _ (s i l _ t)).2 rfl
def Pick (arity : Nat) (u : Universe V) (E : V → V → Prop) (D : V → Prop) (r : V) (n : Nat) (B : V → Prop) :=
 (∀ v,B v → D v) ∧ card u B=n ∧ ((∀ v,¬B v) ∨ (Bounded u E (arity+2) B ∧ B r ∧ deg u.xs E B r≤arity))
theorem assemble (u : Universe V) (T : Tree E) (f : Fan arity E D r c S)
 {y : Nat → Nat} (p : ∀ i,i<arity+1 → Pick arity u E (S i) (c i) (y i) (A i)) :
 (∀ v,merge arity r A v → D v) ∧ card u (merge arity r A)=1+total y (arity+1) ∧
 Bounded u E (arity+2) (merge arity r A) ∧
 ((∃ i,i<arity+1 ∧ y i=0) → deg u.xs E (merge arity r A) r≤arity) := by
 have s := fun i h => (p i h).1
 have sub : ∀ v,merge arity r A v → D v := by
   rintro v (rfl|⟨i,l,t⟩)
   · exact f.root
   exact (f.sub i v (s i l v t)).1
 have used (i) (l : i<arity+1) (v) (t : A i v) :=
   (p i l).2.2.resolve_left (fun e => e v t)
 have walk (v) (a : merge arity r A v) : Width.Walk E (merge arity r A) r v := by
   rcases a with e|⟨i,l,t⟩
   · subst v;exact .refl (.inl rfl)
   have b := used i l v t
   have w := b.1.1 _ _ b.2.1 t
   have start : Width.Walk E (merge arity r A) r (c i) :=
     .edge (.refl (.inl rfl)) (f.base i v (s i l v t)).2 (.inr ⟨i,l,b.2.1⟩)
   clear t b
   induction w with
   | refl => exact start
   | edge _ e h ih => exact .edge ih e (.inr ⟨i,l,h⟩)
 let R := fun v => E r v ∧ merge arity r A v
 have root (v) (a : R v) : ∃ i,i<arity+1 ∧ A i v ∧ v=c i := by
   rcases a with ⟨e,k|⟨i,l,t⟩⟩
   · subst v;exact False.elim (T.loop r e)
   exact ⟨i,l,t,((f.boundary i v r (s i l v t) f.root (T.sym _ _ e)).resolve_left
     (fun m => (f.sub i r m).2 rfl)).2⟩
 refine ⟨sub,?_,⟨fun a b h k => concat (flip T (walk a h)) (walk b k),⟨r,.inl rfl⟩,?_⟩,?_⟩
 · rw [count u f s]

   exact congrArg (fun n => 1+n) (totals (fun i h => (p i h).2.1))
 · rintro v (e|⟨i,l,t⟩)
   · subst v
     apply coverBound u R c (arity+1)
     intro v a
     obtain ⟨i,l,_,e⟩ := root v a
     exact ⟨i,l,e⟩
   by_cases k : v=c i
   · subst v
     apply Nat.le_trans _ (Nat.add_le_add_right (used i l (c i) t).2.2 1)
     apply single (Q:=fun w => E (c i) w ∧ A i w) u.nd r
     rintro w ⟨e,a⟩
     rcases f.boundary i (c i) w (s i l (c i) t) (sub w a) e with b|b
     · left;refine ⟨e,?_⟩
       rcases a with k|⟨j,m,z⟩
       · exact False.elim ((f.sub _ _ b).2 k)
       exact (f.sep i j w b (s j m w z)).symm ▸ z
     exact .inr b.1
   apply Nat.le_trans _ ((used i l v t).1.2.2 v t)
   apply mono
   rintro w ⟨e,a⟩
   have b := (f.boundary i v w (s i l v t) (sub w a) e).resolve_right (fun h => k h.2)
   refine ⟨e,?_⟩
   rcases a with j|⟨j,m,z⟩
   · exact False.elim ((f.sub _ _ b).2 j)
   exact (f.sep i j w b (s j m w z)).symm ▸ z
 rintro ⟨j,h,z⟩

 apply coverBound u R (fun i => if i<j then c i else c (i+1)) arity
 intro v a
 obtain ⟨i,l,t,e⟩ := root v a
 have ne : i≠j := by
   intro eq;subst i
   have := (pos u (A j)).mpr ⟨v,t⟩
   rw [(p j h).2.1,z] at this;omega

 by_cases a : i<j
 · exact ⟨i,by omega,by rw [if_pos a];exact e⟩
 exact ⟨i-1,by omega,by rw [if_neg (show ¬i-1<j by omega),show i-1+1=i by omega];exact e⟩
def Sound (u : Universe V) (E : V → V → Prop) (D : V → Prop) (r : V) (t : Host arity) :=
 size t=card u D ∧ (∀ n,Take t n → ∃ B,Pick arity u E D r n B) ∧
 ∀ n,Inside t n → ∃ B,(∀ v,B v → D v) ∧ card u B=n ∧ Bounded u E (arity+2) B
theorem zero (u : Universe V) (E : V → V → Prop) (D : V → Prop) (r : V) :
 ∃ B,Pick arity u E D r 0 B :=
 ⟨fun _ => False,fun _ h => False.elim h,empty u (fun _ => id),.inl (fun _ => id)⟩
theorem encode (u : Universe V) (T : Tree E) (D : V → Prop) (r : V)
 (co : Conn E D) (dr : D r) (cap : ∀ v,D v → deg u.xs E D v≤arity+2)
 (l : deg u.xs E D r≤arity+1) : ∃ t : Host arity, Sound u E D r t := by
 obtain ⟨c,S,f⟩ := partition (arity:=arity) u T co dr l
 have kids (i : Nat) : ∃ t : Host arity, Sound u E (S i) (c i) t := by
   by_cases h : ∃ v,S i v
   · obtain ⟨v,h⟩ := h
     have a := (f.base i v h).1
     have b := (f.base i v h).2
     have _lt : card u (S i)<card u D :=
       strict (u.all r) (fun w m => (f.sub i w m).1) (fun m => (f.sub i r m).2 rfl) dr
     have g : deg u.xs E (S i) (c i)<deg u.xs E D (c i) :=
       strict (u.all r) (fun w m => ⟨m.1,(f.sub i w m.2).1⟩)
         (fun m => (f.sub i r m.2).2 rfl) ⟨T.sym _ _ b,dr⟩
     have m := cap _ (f.sub i _ a).1
     exact encode u T (S i) (c i) (f.conn i) a
       (fun w e => Nat.le_trans (mono (fun j k => ⟨k.1,(f.sub i j k.2).1⟩))
         (cap w (f.sub i w e).1)) (by omega)
   refine ⟨.nil,(empty u (fun v m => h ⟨v,m⟩)).symm,?_,?_⟩
   · intro n k;cases k;exact zero (arity:=arity) u E _ _
   intro n k;cases k
 let t := fun i => Classical.choose (kids i)
 have ht (i) : Sound u E (S i) (c i) (t i) := Classical.choose_spec (kids i)
 have combine (y : Nat → Nat) (k : ∀ i,i<arity+1 → Take (t i) (y i)) :
     ∃ B,(∀ v,B v → D v) ∧ card u B=1+total y (arity+1) ∧ Bounded u E (arity+2) B ∧
     B r ∧ ((∃ i,i<arity+1 ∧ y i=0) → deg u.xs E B r≤arity) := by
   let A := fun i => if l : i<arity+1 then Classical.choose ((ht i).2.1 _ (k i l)) else fun _ => False
   have p : ∀ i,i<arity+1 → Pick arity u E (S i) (c i) (y i) (A i) := by
     intro i h;dsimp [A];rw [dif_pos h];exact Classical.choose_spec ((ht i).2.1 _ (k i h))
   obtain ⟨s,e,d,m⟩ := assemble u T f p
   exact ⟨_,s,e,d,.inl rfl,m⟩
 refine ⟨.node t,?_,?_,?_⟩
 · have eq : merge arity r S=D := by
     funext v;apply propext;refine ⟨?_,f.cover v⟩
     rintro (e|⟨i,_,a⟩)
     · exact e.symm ▸ dr
     exact (f.sub i v a).1
   have z := count u f (A:=S) (fun _ _ _ => id)
   rw [eq] at z

   rw [size,z];exact congrArg (fun n => 1+n) (totals (fun i _ => (ht i).1))
 · intro n k
   cases k with
   | skip => exact zero (arity:=arity) u E _ _
   | join y k g =>
     obtain ⟨B,s,e,d,m,a⟩ := combine y k
     exact ⟨B,s,e,.inr ⟨d,m,a g⟩⟩
 intro n k
 cases k with
 | here y k =>
   obtain ⟨B,s,e,d,_⟩ := combine y k
   exact ⟨B,s,e,d⟩
 | @down _ i n _h k =>
   obtain ⟨B,s,e,d⟩ := (ht i).2.2 _ k
   exact ⟨B,fun v a => (f.sub i v (s v a)).1,e,d⟩
termination_by card u D
decreasing_by exact _lt
theorem forwardOrder {K n : Nat} (k : 1≤K) (h : Peeled arity K n) : Encoded arity K n := by
 obtain ⟨V,u,E,D,x,y,T,p,_,d,l,b,rfl⟩ := h
 obtain ⟨t,z,a,g⟩ := encode (arity:=arity) u T D y p.core p.root d.2.2.1 l
 refine ⟨t,⟨?_,?_⟩,by rw [z]⟩
 · intro m w
   obtain ⟨B,s,e,f⟩ := g m w
   exact e ▸ d.2.2.2 B f s
 intro m w
 obtain ⟨B,s,e,f⟩ := a m w
 rcases f with no|⟨v,o,j⟩
 · rw [←e,empty u no];exact k
 rw [←e];exact b B v s o j
end General
