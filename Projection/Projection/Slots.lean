import LeafBridge
namespace Slots
open Census Width Transfer Extremal Classical
variable {V : Type} {E : V → V → Prop} {D : V → Prop} {r : V}
theorem flip (T : Tree E) {a b : V} (w : Width.Walk E D a b) : Width.Walk E D b a := by
 have go {i j k : V} (p : Width.Walk E D i j) (q : Width.Walk E D j k) :
     Width.Walk E D i k := by
   induction q with
   | refl => exact p
   | edge _ e h ih => exact .edge ih e h
 induction w with
 | refl h => exact .refl h
 | edge w e h ih =>
   apply go (.edge (.refl h) (T.sym _ _ e) _) ih
   cases w with
   | refl k => exact k
   | edge _ _ k => exact k
theorem concat {i j k : V} (p : Width.Walk E D i j) (q : Width.Walk E D j k) :
     Width.Walk E D i k := by
 induction q with
 | refl => exact p
 | edge _ e h ih => exact .edge ih e h
theorem ends {i j : V} (p : Width.Walk E D i j) : D j := by
 cases p with
 | refl h => exact h
 | edge _ _ h => exact h
structure Fan (E : V → V → Prop) (D : V → Prop) (r : V)
 (c : Nat → V) (S : Nat → V → Prop) : Prop where
 root : D r
 cover : ∀ v,D v → v=r ∨ ∃ i,i<3 ∧ S i v
 sub : ∀ i v,S i v → D v ∧ v≠r
 sep : ∀ i j v,S i v → S j v → i=j
 conn : ∀ i, Conn E (S i)
 base : ∀ i v,S i v → S i (c i) ∧ E r (c i)
 boundary : ∀ i v w,S i v → D w → E v w → S i w ∨ (w=r ∧ v=c i)
theorem partition (u : Universe V) (T : Tree E) (d : Conn E D) (dr : D r)
 (h : deg u.xs E D r≤3) : ∃ c S,Fan E D r c S := by
 let N := fun v => E r v ∧ D v
 let n := card u N
 have hn : n≤3 := h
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
def merge (r : V) (A : Nat → V → Prop) (v : V) := v=r ∨ ∃ i,i<3 ∧ A i v
theorem count (u : Universe V) (f : Fan E D r c S)
 (s : ∀ i,i<3 → ∀ v,A i v → S i v) :
 card u (merge r A)=1+total (fun i => card u (A i)) 3 := by
 let U := fun n v => ∃ i,i<n ∧ A i v
 have z (n : Nat) (h : n≤3) : card u (U n)=total (fun i => card u (A i)) n := by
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
 have eq : merge r A=fun v => U 3 v ∨ v=r := funext fun _ => propext or_comm
 rw [eq,plusPoint,z 3 (by decide),Nat.add_comm]
 rintro ⟨i,l,t⟩
 exact (f.sub _ _ (s i l _ t)).2 rfl
def Pick (u : Universe V) (E : V → V → Prop) (D : V → Prop) (r : V) (n : Nat) (B : V → Prop) :=
 (∀ v,B v → D v) ∧ card u B=n ∧ ((∀ v,¬B v) ∨ (Bounded u E 4 B ∧ B r ∧ deg u.xs E B r≤2))
theorem assemble (u : Universe V) (T : Tree E) (f : Fan E D r c S)
 {y : Nat → Nat} (p : ∀ i,i<3 → Pick u E (S i) (c i) (y i) (A i)) :
 (∀ v,merge r A v → D v) ∧ card u (merge r A)=1+total y 3 ∧
 Bounded u E 4 (merge r A) ∧
 ((∃ i,i<3 ∧ y i=0) → deg u.xs E (merge r A) r≤2) := by
 have s := fun i h => (p i h).1
 have sub : ∀ v,merge r A v → D v := by
   rintro v (rfl|⟨i,l,t⟩)
   · exact f.root
   exact (f.sub i v (s i l v t)).1
 have used (i) (l : i<3) (v) (t : A i v) :=
   (p i l).2.2.resolve_left (fun e => e v t)
 have walk (v) (a : merge r A v) : Width.Walk E (merge r A) r v := by
   rcases a with e|⟨i,l,t⟩
   · subst v;exact .refl (.inl rfl)
   have b := used i l v t
   have w := b.1.1 _ _ b.2.1 t
   have start : Width.Walk E (merge r A) r (c i) :=
     .edge (.refl (.inl rfl)) (f.base i v (s i l v t)).2 (.inr ⟨i,l,b.2.1⟩)
   clear t b
   induction w with
   | refl => exact start
   | edge _ e h ih => exact .edge ih e (.inr ⟨i,l,h⟩)
 let R := fun v => E r v ∧ merge r A v
 have root (v) (a : R v) : ∃ i,i<3 ∧ A i v ∧ v=c i := by
   rcases a with ⟨e,k|⟨i,l,t⟩⟩
   · subst v;exact False.elim (T.loop r e)
   exact ⟨i,l,t,((f.boundary i v r (s i l v t) f.root (T.sym _ _ e)).resolve_left
     (fun m => (f.sub i r m).2 rfl)).2⟩
 have bound (a b : V) (h : ∀ v,R v → v=a ∨ v=b) : card u R≤2 := by
   have z : card u (fun v => v=a)=1 := unique u a rfl (fun _ t => t)
   exact Nat.le_trans (single u.nd b h) (by change card u (fun v => v=a)+1≤2;omega)
 have all (v) (a : R v) : (v=c 0 ∨ v=c 1) ∨ v=c 2 := by
   obtain ⟨i,l,_,e⟩ := root v a
   have k : i=0 ∨ i=1 ∨ i=2 := by omega
   rcases k with rfl|rfl|rfl <;> simp [e]
 refine ⟨sub,?_,⟨fun a b h k => concat (flip T (walk a h)) (walk b k),⟨r,.inl rfl⟩,?_⟩,?_⟩
 · rw [count u f s]
   simp [total,(p 0 (by decide)).2.1,(p 1 (by decide)).2.1,(p 2 (by decide)).2.1]
 · rintro v (e|⟨i,l,t⟩)
   · subst v
     have z : card u (fun w => w=c 0)=1 := unique u _ rfl (fun _ a => a)
     have m := single (P:=fun w => w=c 0 ∨ w=c 1) (Q:=fun w => w=c 0) u.nd (c 1) (fun _ a => a)
     exact Nat.le_trans (single u.nd (c 2) all) (Nat.add_le_add_right (Nat.le_trans m (by unfold card at z;omega : _ ≤ 2)) 1)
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
 apply bound (c ((j+1)%3)) (c ((j+2)%3))
 intro v a
 obtain ⟨i,l,t,e⟩ := root v a
 have ne : i≠j := by
   intro eq;subst i
   have := (pos u (A j)).mpr ⟨v,t⟩
   rw [(p j h).2.1,z] at this;omega
 have k : i=(j+1)%3 ∨ i=(j+2)%3 := by omega
 exact k.imp (fun m => e.trans (congrArg c m)) (fun m => e.trans (congrArg c m))
def Sound (u : Universe V) (E : V → V → Prop) (D : V → Prop) (r : V) (t : Host 2) :=
 size t=card u D ∧ (∀ n,Take t n → ∃ B,Pick u E D r n B) ∧
 ∀ n,Inside t n → ∃ B,(∀ v,B v → D v) ∧ card u B=n ∧ Bounded u E 4 B
theorem zero (u : Universe V) (E : V → V → Prop) (D : V → Prop) (r : V) :
 ∃ B,Pick u E D r 0 B :=
 ⟨fun _ => False,fun _ h => False.elim h,empty u (fun _ => id),.inl (fun _ => id)⟩
theorem encode (u : Universe V) (T : Tree E) (D : V → Prop) (r : V)
 (co : Conn E D) (dr : D r) (cap : ∀ v,D v → deg u.xs E D v≤4)
 (l : deg u.xs E D r≤3) : ∃ t, Sound u E D r t := by
 obtain ⟨c,S,f⟩ := partition u T co dr l
 have kids (i : Nat) : ∃ t, Sound u E (S i) (c i) t := by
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
   · intro n k;cases k;exact zero u E _ _
   intro n k;cases k
 let t := fun i => Classical.choose (kids i)
 have ht (i) : Sound u E (S i) (c i) (t i) := Classical.choose_spec (kids i)
 have combine (y : Nat → Nat) (k : ∀ i,i<3 → Take (t i) (y i)) :
     ∃ B,(∀ v,B v → D v) ∧ card u B=1+total y 3 ∧ Bounded u E 4 B ∧
     B r ∧ ((∃ i,i<3 ∧ y i=0) → deg u.xs E B r≤2) := by
   let A := fun i => if l : i<3 then Classical.choose ((ht i).2.1 _ (k i l)) else fun _ => False
   have p : ∀ i,i<3 → Pick u E (S i) (c i) (y i) (A i) := by
     intro i h;dsimp [A];rw [dif_pos h];exact Classical.choose_spec ((ht i).2.1 _ (k i h))
   obtain ⟨s,e,d,m⟩ := assemble u T f p
   exact ⟨_,s,e,d,.inl rfl,m⟩
 refine ⟨.node t,?_,?_,?_⟩
 · have eq : merge r S=D := by
     funext v;apply propext;refine ⟨?_,f.cover v⟩
     rintro (e|⟨i,_,a⟩)
     · exact e.symm ▸ dr
     exact (f.sub i v a).1
   have z := count u f (A:=S) (fun _ _ _ => id)
   rw [eq] at z
   simp [size,z,total,(ht 0).1,(ht 1).1,(ht 2).1]
 · intro n k
   cases k with
   | skip => exact zero u E _ _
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
theorem forwardOrder {K n : Nat} (k : 1≤K) (h : Peeled K n) : Encoded K n := by
 obtain ⟨V,u,E,D,x,y,T,p,_,d,l,b,rfl⟩ := h
 obtain ⟨t,z,a,g⟩ := encode u T D y p.core p.root d.2.2.1 l
 refine ⟨t,⟨?_,?_⟩,by rw [z]⟩
 · intro m w
   obtain ⟨B,s,e,f⟩ := g m w
   exact e ▸ d.2.2.2 B f s
 intro m w
 obtain ⟨B,s,e,f⟩ := a m w
 rcases f with no|⟨v,o,j⟩
 · rw [←e,empty u no];exact k
 rw [←e];exact b B v s o j
theorem fourUpper {C : Type} (w : Universe C) (q : w.xs.length=4)
 (W : Nat) (l : 4≤W) (K : Nat) (e : K=(W-2)/2) :
 ∃ N k : Nat,Largest 4 K N ∧ Sharp w W (2*N+2) ∧
 3*2^k≤2*(K+2) ∧ 2*(K+2)<3*2^(k+1) ∧
 2*(N : Int)+2≤Digits.total (2^k)+Digits.total (K+2-2^k) := by
 obtain ⟨N,g,s⟩ := arbitraryBudget w (by omega) W (by omega)
 rw [q,show 4-2=2 by decide,←e] at g
 rw [q,show 4-2=2 by decide] at s
 obtain ⟨M,k,o,a,b,d⟩ := fourTree (K:=K) (by omega)
 refine ⟨N,k,g,s,a,b,?_⟩
 have z : N≤M := by
   by_cases h : 1<N
   · obtain ⟨t,j,rfl⟩ := forwardOrder (by omega) ((peeledOrder h).mp g.1)
     exact o.1 t j
   obtain ⟨t,_,r⟩ := o.2;omega
 omega
end Slots
