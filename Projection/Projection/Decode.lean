import Address
namespace Slots
open Width Transfer Census Classical Extremal
variable {V : Type} {E : V → V → Prop} {D B : V → Prop} {r : V} {c : Nat → V} {S : Nat → V → Prop}
theorem gap (u : Universe V) (f : Fan E D r c S) (h : deg u.xs E B r≤2) :
 ∃ i,i<3 ∧ ∀ v, ¬(B v ∧ S i v ∧ B (c i)) := by
 apply byContradiction
 intro no
 have g (i) (l : i<3) : S i (c i) ∧ E r (c i) ∧ B (c i) := by
   apply byContradiction;intro a
   apply no;refine ⟨i,l,?_⟩
   rintro v ⟨_,t,b⟩
   exact a ⟨(f.base i v t).1,(f.base i v t).2,b⟩
 have ne (i j) (l : i<3) (k : j<3) (d : i≠j) : c i≠c j :=
   fun e => d (f.sep _ _ _ (g i l).1 (e.symm ▸ (g j k).1))
 let P := fun v => v=c 0 ∨ v=c 1
 have e : card u P=2 := by
   dsimp only [P]
   rw [plusPoint u (fun v => v=c 0) (c 1) (ne 1 0 (by decide) (by decide) (by decide)),
     unique u (p:=fun v => v=c 0) _ rfl (fun _ m => m)]
 have z : card u P<deg u.xs E B r := by
   apply strict (u.all (c 2)) _ _ (g 2 (by decide)).2
   · rintro v (m|m)
     · subst v;exact (g 0 (by decide)).2
     subst v;exact (g 1 (by decide)).2
   intro m;exact m.elim (ne 2 0 (by decide) (by decide) (by decide)) (ne 2 1 (by decide) (by decide) (by decide))
 omega

theorem within (T : Tree E) (f : Fan E D r c S) (s : ∀ v,B v → D v)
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

def Complete (u : Universe V) (E : V → V → Prop) (D : V → Prop) (r : V) (t : Host 2) :=
 size t=card u D ∧ (∀ v,D v → deg u.xs E D v≤4) ∧ deg u.xs E D r≤3 ∧
 ∀ B,Bounded u E 4 B → (∀ v,B v → D v) →
 Inside t (card u B) ∧ (B r → deg u.xs E B r≤2 → Take t (card u B))

theorem complete (u : Universe V) (T : Tree E) {t : Host 2} (m : Model E D r t) :
 Complete u E D r t := by
 induction m with
 | @nil D r h =>
   refine ⟨(empty u h).symm,fun v a => False.elim (h v a),?_,?_⟩
   · have z : deg u.xs E D r=0 := empty u (fun v k => h v k.2);omega
   rintro B ⟨_,⟨v,a⟩,_⟩ s;exact False.elim (h v (s v a))
 | @node D r c S t f _ ih =>
   have eq : merge r S=D := by
     funext v;apply propext;refine ⟨?_,f.cover v⟩
     rintro (e|⟨i,_,a⟩)
     · exact e.symm ▸ f.root
     exact (f.sub i v a).1
   have cap : deg u.xs E D r≤3 := by
     have a : card u (fun v => v=c 0)=1 := unique u _ rfl (fun _ h => h)
     have b := single (P:=fun w => w=c 0 ∨ w=c 1) (Q:=fun w => w=c 0) u.nd (c 1) (fun _ h => h)
     apply Nat.le_trans _ (Nat.add_le_add_right (Nat.le_trans b (by unfold card at a;omega : _ ≤ 2)) 1)
     apply single u.nd (c 2)
     rintro v ⟨e,d⟩
     rcases f.cover v d with h|⟨i,l,z⟩
     · subst v;exact False.elim (T.loop _ e)
     have g := ((f.boundary i v r z f.root (T.sym _ _ e)).resolve_left
       (fun k => (f.sub i r k).2 rfl)).2
     have k : i=0 ∨ i=1 ∨ i=2 := by omega
     rcases k with rfl|rfl|rfl <;> simp [g]
   refine ⟨?_,?_,cap,?_⟩
   · have z := count u f (A:=S) (fun _ _ _ => id)
     rw [eq] at z
     simp [size,z,total,(ih 0 (by decide)).1,(ih 1 (by decide)).1,(ih 2 (by decide)).1]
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
     have kids (i) (l : i<3) : Take (t i) (card u (A i)) := by
       by_cases a : ∃ v,A i v
       · obtain ⟨v,h⟩ := a
         have o := root i v h
         have z : deg u.xs E (A i) (c i)<deg u.xs E B (c i) :=
           strict (u.all r) (fun _ j => ⟨j.1,j.2.1⟩) (fun j => (f.sub i r j.2.2).2 rfl)
             ⟨T.sym _ _ (f.base i v h.2).2,br⟩
         have g := b.2.2 _ o.1
         have a1 : Bounded u E 4 (A i) := by
           refine ⟨?_,⟨v,h⟩,fun j k => Nat.le_trans (mono (fun _ m => ⟨m.1,m.2.1⟩)) (b.2.2 j k.1)⟩
           intro x y a d
           exact ((within T f s a.2 (b.1 x y a.1 d.1)).resolve_right (fun j => j.1 d.2)).2
         exact ((ih i l).2.2.2 _ a1 (fun _ j => j.2)).2 o (by omega)
       rw [empty u (p:=A i) (fun w t => a ⟨w,t⟩)];exact .skip _
     have e : merge r A=B := by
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

theorem reverseOrder {K n : Nat} (l : 1<n) (h : Encoded K n) : Peeled K n := by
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
 Peeled K n ↔ Encoded K n := ⟨forwardOrder k,reverseOrder l⟩

theorem fourExact {C : Type} (w : Universe C) (q : w.xs.length=4)
 (W : Nat) (l : 4≤W) (K : Nat) (e : K=(W-2)/2) :
 ∃ N k : Nat,Largest 4 K N ∧ Sharp w W (2*N+2) ∧
 3*2^k≤2*(K+2) ∧ 2*(K+2)<3*2^(k+1) ∧
 2*(N : Int)+2=Digits.total (2^k)+Digits.total (K+2-2^k) :=
 fourConditional w q W l e (fun _ a => equivalence (by omega) a)
end Slots

theorem Slots.fourBudget {C : Type} (w : Census.Universe C) (q : w.xs.length=4)
 (K : Nat) (l : 1≤K) :
 ∃ N k : Nat,Census.Largest 4 K N ∧ Census.Sharp w (2*K+2) (2*N+2) ∧
 3*2^k≤2*(K+2) ∧ 2*(K+2)<3*2^(k+1) ∧
 2*(N : Int)+2=Digits.total (2^k)+Digits.total (K+2-2^k) :=
 Slots.fourExact w q _ (by omega) K (by omega)
