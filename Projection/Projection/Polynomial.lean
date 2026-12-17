import PortCount
namespace EnumTree
open Classical Census Width Minimal Transfer
variable {V C P : Type} {E : V → V → Prop} {loc : P → V}
 {F D : V → Prop} {L : V → C → Prop} {W : P → C → Prop}
def used (W : P → C → Prop) (i : P) := ∃ c,W i c
def allowed (loc : P → V) (W : P → C → Prop) (v : V) (c : C) :=
 ¬∃ i,loc i=v ∧ W i c
def Word (E : V → V → Prop) (loc : P → V) (W : P → C → Prop) :=
 ∃ x, Prime E loc x (used W) ∧ ∀ i c,W i c ↔ used W i ∧ x i=c
def Class (E : V → V → Prop) (loc : P → V) (F : V → Prop) (W : P → C → Prop) :=
 Word E loc W ∧ Crit E F (allowed loc W)
def missingAt (L : V → C → Prop) (t : V × C) := ¬L t.1 t.2

theorem listsEq {x : P → C} (e : ∀ i c,W i c ↔ used W i ∧ x i=c) :
 allowed loc W=avail loc x (used W) := by
 funext v c;apply propext
 constructor
 · exact fun h i t l k => h ⟨i,l,(e i c).mpr ⟨t,k⟩⟩
 rintro h ⟨i,l,k⟩
 exact h i ((e i c).mp k).1 l ((e i c).mp k).2
theorem decoded (d : Display loc (missingAt L) W) : L=allowed loc W := by
 funext v c;apply propext
 constructor
 · rintro h ⟨i,rfl,t⟩;exact d.hit i c t h
 exact fun h => byContradiction (fun k => h (d.cover v c k))
theorem repr (a : C) (fn : ∀ i c b,W i c → W i b → c=b) :
 ∃ x : P → C,∀ i c,W i c ↔ used W i ∧ x i=c := by
 refine ⟨fun i => if h : used W i then choose h else a,?_⟩
 intro i c
 by_cases h : used W i
 · simp only [dif_pos h]
   exact ⟨fun t => ⟨h,fn _ _ _ (choose_spec h) t⟩,fun t => t.2 ▸ choose_spec h⟩
 exact iff_of_false (fun t => h ⟨c,t⟩) (fun t => h t.1)

theorem forward (h : Class E loc F W) :
 Good E F (allowed loc W) ∧ Display loc (missingAt (allowed loc W)) W := by
 obtain ⟨⟨x,p,e⟩,k⟩ := h
 have c := k;rw [listsEq e] at c
 refine ⟨⟨k,?_⟩,⟨fun i b m t => t ⟨i,rfl,m⟩,?_,?_,?_⟩⟩
 · rintro v n b ⟨i,rfl,t⟩
   exact n (essential p c i ⟨b,t⟩).1
 · intro v b m;exact byContradiction (fun t => m t)
 · intro i a b l r;exact ((e i a).mp l).2.symm.trans ((e i b).mp r).2
 intro i j b z l r
 exact (essential p c j ⟨b,r⟩).2 i ⟨b,l⟩ z (((e i b).mp l).2.trans ((e j b).mp r).2.symm)

theorem backward (u : Universe V) (T : Tree E) (a : C) (rich : Rich C)
 (g : Good E F L) (d : Display loc (missingAt L) W) : Class E loc F W := by
 obtain ⟨x,e⟩ := repr a d.fn
 have k := g.1
 rw [decoded d] at k
 refine ⟨⟨x,⟨?_,?_⟩,e⟩,k⟩
 · rw [listsEq e] at k
   rintro ⟨f,l,b⟩
   exact k.bad ⟨f,fun v _ => l v trivial,fun v w _ _ => b v w trivial trivial⟩
 intro i si
 have wi := (e i (x i)).mpr ⟨si,rfl⟩
 have n : ¬L (loc i) (x i) := d.hit i _ wi
 have h : F (loc i) := byContradiction (fun m => n (g.2 _ m _))
 obtain ⟨f,t,l,b⟩ := repair T g.1 _ h _ n
 apply Width.extend T u.xs u.all F (conn T g.1) ⟨_,h⟩ _ f
 · refine ⟨?_,b⟩
   rintro v hv j ⟨sj,ne⟩ rfl eq
   have wj := (e j _).mpr ⟨sj,eq⟩
   by_cases z : loc j=loc i
   · rw [z,t] at wj;exact ne (d.uniq j i _ z wj wi)
   exact d.hit j _ wj (l _ hv z)
 intro v m c
 obtain ⟨b,k,_⟩ := rich c c
 refine ⟨b,?_,k⟩
 rintro j ⟨sj,_⟩ rfl eq
 exact d.hit j b ((e j b).mpr ⟨sj,eq⟩) (g.2 _ m b)

theorem included (u : Universe V) (w : Universe C) (T : Tree E) (a : C)
 (q : 2≤w.xs.length) (h : Class E loc F W) (k : Class E loc D W) : ∀ i,F i → D i := by
 apply hull u T (conn T k.2) (inhabitedCore a k.2)
 intro i fi n
 rw [localDegree u w T a h.2 i fi]
 have e : allowed loc W i=fun _ => True := funext fun c => propext (iff_true_intro ((forward k).1.2 i n c))
 have t : card w (fun _ => True)=w.xs.length := by simp [card,number]
 rw [e,t];exact q

theorem uniqueCore (u : Universe V) (w : Universe C) (T : Tree E) (a : C)
 (q : 2≤w.xs.length) (h : Class E loc F W) (k : Class E loc D W) : F=D :=
 funext fun i => propext ⟨included u w T a q h k i,included u w T a q k h i⟩

def Admitted (u : Universe V) (E : V → V → Prop) (q : Nat) (p : V → Nat) (F : V → Prop) :=
 Conn E F ∧ (∃ v,F v) ∧ ∀ v,F v → q≤deg u.xs E F v+p v
noncomputable def weight (u : Universe V) (E : V → V → Prop) (q : Nat) (p : V → Nat)
 (F : V → Prop) (r : V) :=
 prod (factor u E q r F) u.xs *
 prod (fun v => if F v then fall (p v) (q-deg u.xs E F v) else 1) u.xs

theorem multiplicity (u : Universe V) (w : Universe C) (z : Universe P)
 (T : Tree E) (a : C) (rich : Rich C) (loc : P → V) (co : Conn E F) (r : V) (fr : F r) :
 Amount (Class E loc F : (P → C → Prop) → Prop)
 (weight u E w.xs.length (ports z loc) F r) := by
 apply fibres (listFormula u w T a co r fr) (fun L W => Display loc (missingAt L) W)
 · intro L g
   have h := portFormula u w z loc (missingAt L)
   have e : (fun v => fall (ports z loc v) (card w (fun c => missingAt L (v,c)))) =
       (fun v => if F v then fall (ports z loc v) (w.xs.length-deg u.xs E F v) else 1) := by
     funext v
     change fall _ (card w (fun c => ¬L v c))=_
     by_cases b : F v
     · rw [if_pos b,localDegree u w T a g.1 v b]
       have t := compl w (L v)
       rw [show w.xs.length-card w (L v)=card w (fun c => ¬L v c) by omega]
     rw [if_neg b,empty w (p:=fun c => ¬L v c) (fun c m => m (g.2 v b c))];rfl
   rw [e] at h;exact h
 · exact fun _ _ _ _ _ i j => (decoded i).trans (decoded j).symm
 intro W
 exact ⟨fun h => ⟨_,forward h⟩,fun ⟨_,g,d⟩ => backward u T a rich g d⟩

theorem powers (xs : List V) : ∃ l : List (V → Prop),∀ F,(∀ i,F i → i∈xs) → F∈l := by
 induction xs with
 | nil =>
   refine ⟨[fun _ => False],?_⟩
   intro F s
   exact List.mem_singleton.mpr (funext fun i => propext (iff_false_intro (fun h => by have := s i h;contradiction)))
 | cons x xs ih =>
   obtain ⟨l,g⟩ := ih
   refine ⟨l++l.map (fun A => addLeaf A x),?_⟩
   intro F s;rw [List.mem_append]
   by_cases a : F x
   · let D := fun i => F i ∧ i≠x
     have e : addLeaf D x=F := by
       funext i;apply propext
       exact ⟨fun h => h.elim And.left (fun k => k.symm ▸ a),
         fun h => or_iff_not_imp_left.mpr (fun n => byContradiction (fun t => n ⟨h,t⟩))⟩
     exact .inr (List.mem_map.mpr ⟨D,g D (fun i h => (List.mem_cons.mp (s i h.1)).resolve_left h.2),e⟩)
   exact .inl (g F (fun i h => (List.mem_cons.mp (s i h)).resolve_left (fun e => a (e ▸ h))))

theorem uniqueList {X : Type} (l : List X) : ∃ m : List X,m.Nodup ∧ ∀ x,x∈l → x∈m := by
 induction l with
 | nil => exact ⟨[],by simp⟩
 | cons x l ih =>
   obtain ⟨m,d,a⟩ := ih
   by_cases h : x∈m
   · exact ⟨m,d,fun v b => (List.mem_cons.mp b).elim (fun e => e.symm ▸ h) (a v)⟩
   exact ⟨x::m,List.nodup_cons.mpr ⟨h,d⟩,fun v b => List.mem_cons.mpr ((List.mem_cons.mp b).imp id (a v))⟩

theorem enumerate (u : Universe V) (p : (V → Prop) → Prop) :
 ∃ l : List (V → Prop),l.Nodup ∧ ∀ F,F∈l ↔ p F := by
 obtain ⟨l,a⟩ := powers u.xs
 obtain ⟨m,b,c⟩ := uniqueList l
 refine ⟨m.filter (fun F => decide (p F)),List.Nodup.sublist (List.filter_sublist _) b,?_⟩
 intro F
 have t := c F (a F (fun i _ => u.all i))
 simp [t]

theorem meaning (E : V → V → Prop) (loc : P → V) (x : P → C) (S : P → Prop) :
 Word E loc (fun i c => S i ∧ x i=c) ↔ Prime E loc x S := by
 let W := fun i c => S i ∧ x i=c
 have e : used W=S := funext fun i => propext ⟨fun ⟨_,h⟩ => h.1,fun k => ⟨x i,k,rfl⟩⟩
 have eq : ∀ i c,W i c ↔ used W i ∧ x i=c := by rw [e];exact fun _ _ => Iff.rfl
 change Word E loc W ↔ _
 constructor
 · rintro ⟨y,p,m⟩
   rw [e] at p m
   have t (A : P → Prop) (s : ∀ i,A i → S i) : extendible E loc y A ↔ extendible E loc x A := by
     have b : avail loc y A=avail loc x A := by
       funext v c;apply propext
       have g (i) (a : A i) : y i=x i := ((m i _).mp ⟨s i a,rfl⟩).2
       exact ⟨fun h i a l z => h i a l ((g i a).trans z),fun h i a l z => h i a l ((g i a).symm.trans z)⟩
     unfold extendible;rw [b]
   exact ⟨fun h => p.1 ((t S (fun _ => id)).mpr h),
     fun i a => (t _ (fun _ k => k.1)).mp (p.2 i a)⟩
 exact fun h => ⟨x,by rw [e];exact h,eq⟩

noncomputable def coefficient (u : Universe V) (E : V → V → Prop) (q : Nat)
 (p : V → Nat) (root : (V → Prop) → V) (k : Nat) (F : V → Prop) :=
 if (q-2)*card u F+2=k then weight u E q p F (root F) else 0

theorem polynomial (u : Universe V) (w : Universe C) (z : Universe P)
 (T : Tree E) (q : 3≤w.xs.length) (loc : P → V)
 (l : List (V → Prop)) (nd : l.Nodup)
 (all : ∀ F,F∈l ↔ Admitted u E w.xs.length (ports z loc) F)
 (root : (V → Prop) → V) (hr : ∀ F,F∈l → F (root F)) (k : Nat) :
 Amount (fun W : P → C → Prop => Word E loc W ∧ card z (used W)=k)
   (sum (coefficient u E w.xs.length (ports z loc) root k) l) := by
 obtain ⟨⟨a,_⟩,rich⟩ := palette w q
 let R := fun F (W : P → C → Prop) => Class E loc F W ∧ (w.xs.length-2)*card u F+2=k
 have b (F) (h : F∈l) : Amount (R F) (coefficient u E w.xs.length (ports z loc) root k F) := by
   unfold coefficient;split
   · rename_i g
     have e : R F=Class E loc F := funext fun W => propext ⟨And.left,fun t => ⟨t,g⟩⟩
     rw [e];exact multiplicity u w z T a rich loc ((all F).mp h).1 _ (hr F h)
   rename_i g
   exact noneOf _ (fun _ t => g t.2)
 have t := blocks l nd R _ b (fun _ _ _ _ _ i j => uniqueCore u w T a (Nat.le_trans (by decide : 2≤3) q) i.1 j.1)
 have e : (fun W : P → C → Prop => Word E loc W ∧ card z (used W)=k)=
     (fun W => ∃ F,F∈l ∧ R F W) := by
   funext W;apply propext;constructor
   · rintro ⟨⟨x,p,m⟩,f⟩
     obtain ⟨F,_,c⟩ := extract (E:=E) (L:=avail loc x (used W)) u.xs u.all (fun _ => True) p.1
     refine ⟨F,(all F).mpr ⟨conn T c,inhabitedCore a c,demand u w z T a c⟩,
       ⟨⟨x,p,m⟩,by rw [listsEq m];exact c⟩,(exponent u w z T a (Nat.le_trans (by decide : 2≤3) q) p c).symm.trans f⟩
   rintro ⟨F,_,⟨⟨x,p,m⟩,c⟩,f⟩
   rw [listsEq m] at c
   exact ⟨⟨x,p,m⟩,(exponent u w z T a (Nat.le_trans (by decide : 2≤3) q) p c).trans f⟩
 rw [e];exact t
end EnumTree

namespace EnumTree
open Classical Census Width
def factorial : Nat → Nat
 | 0 => 1
 | n+1 => (n+1)*factorial n
theorem fallingFactorial (a b : Nat) (h : b≤a) :
 fall a b * factorial (a-b) = factorial a := by
 induction b with
 | zero => simp [fall]
 | succ b ih =>
   rw [fall,Nat.mul_assoc,←ih (by omega)]
   have e : a-b=a-(b+1)+1 := by omega
   exact congrArg (fun n => fall a b*n)
     (show (a-b)*factorial (a-(b+1))=factorial (a-b) by rw [e,factorial])

theorem allCoefficients {V C P : Type} {E : V → V → Prop}
 (u : Universe V) (w : Universe C) (z : Universe P)
 (T : Tree E) (v : V) (q : 3≤w.xs.length) (loc : P → V) :
 ∃ (l : List (V → Prop)) (root : (V → Prop) → V), l.Nodup ∧
 (∀ F,F∈l ↔ Admitted u E w.xs.length (ports z loc) F) ∧
 (∀ F,F∈l → F (root F)) ∧ ∀ k,
 Amount (fun W : P → C → Prop => Word E loc W ∧ card z (used W)=k)
   (sum (coefficient u E w.xs.length (ports z loc) root k) l) := by
 obtain ⟨l,d,h⟩ := enumerate u (Admitted u E w.xs.length (ports z loc))
 let r := fun F : V → Prop => if a : ∃ i,F i then choose a else v
 have s (F) (b : F∈l) : F (r F) := by
   have a := ((h F).mp b).2.1
   dsimp only [r];rw [dif_pos a];exact choose_spec a
 exact ⟨l,r,d,h,s,polynomial u w z T q loc l d h r s⟩
end EnumTree
