import Induced
namespace Census
open Classical Width Minimal Transfer Projection
variable {V C P : Type} {E : V → V → Prop} {u : Universe V} {q K : Nat}
theorem paths (T : Tree E) (x y : V) : ∃ D n,Route E y x D n := by
 let R := fun i => ∃ D n,Route E i x D n
 apply byContradiction;intro no
 obtain ⟨a,b,⟨D,n,h⟩,k,e⟩ := T.cross R ⟨x,_,0,.one x⟩ ⟨y,no⟩
 have reached (i : V) (s : R i) (j : V) (t : E i j) : R j := by
   obtain ⟨D,n,g⟩ := s
   by_cases p : D j
   · have both {r l F m} (w : Route E r l F m) :
       ∀ v,F v → (∃ A k,Route E v l A k ∧ ∀ z,A z → F z) ∧
         (∃ A k,Route E v r A k ∧ ∀ z,A z → F z) := by
       induction w with
       | one x =>
         intro v z;change v=x at z;subst v
         exact ⟨⟨_,_,.one x,fun _ h => h⟩,⟨_,_,.one x,fun _ h => h⟩⟩
       | flip _ ih => exact fun v h => (ih v h).symm
       | @add x y z D n w nz f ih =>
         intro v m
         rcases m with d|l
         · obtain ⟨⟨A,r,h,sub⟩,⟨B,l,g,b⟩⟩ := ih _ d
           refine ⟨⟨_,_,h,fun _ a => .inl (sub _ a)⟩,
             ⟨_,_,.flip (.add (.flip g) (fun a => nz (b _ a)) f),?_⟩⟩
           intro i a; exact a.imp_left (b i)
         subst v
         exact ⟨⟨_,_,.add w nz f,fun _ a => a⟩,⟨_,_,.one _,fun _ a => .inr a⟩⟩
     obtain ⟨A,m,r,_⟩ := (both g j p).1
     exact ⟨A,m,r⟩
   exact ⟨_,_,.add g p (T.sym _ _ t)⟩
 exact k (reached a ⟨D,n,h⟩ b e)
def ball (E : V → V → Prop) (a : V) : Nat → V → Prop
| 0 => fun x => x=a
| n+1 => fun x => ball E a n x ∨ ∃ y,ball E a n y ∧ E y x
def volume (q : Nat) : Nat → Nat
| 0 => 1
| n+1 => volume q n + volume q n*q
theorem inBall (T : Tree E) {a x : V} {F : V → Prop} {n : Nat}
 (p : Route E x a F n) :
 ball E a n x ∧ ball E x n a := by
 have chain (v w : V) (e : E v w) (k : Nat) :
     ∀ i, ball E v k i → ball E w (k+1) i := by
   induction k with
   | zero =>
     intro i h;change i=v at h;subst i;exact .inr ⟨w,rfl,T.sym _ _ e⟩
   | succ k ih =>
     intro i h;rcases h with h|⟨j,m,f⟩
     · exact .inl (ih _ h)
     exact .inr ⟨j,ih _ m,f⟩
 induction p with
 | one => exact ⟨rfl,rfl⟩
 | flip _ ih => exact ih.symm
 | add _ _ e ih => exact ⟨.inr ⟨_,ih.1,T.sym _ _ e⟩,chain _ _ (T.sym _ _ e) _ _ ih.2⟩
theorem ballBound (u : Universe V) (a : V) (cap : ∀ v, deg u.xs E (fun _ => True) v≤q)
 (n : Nat) : card u (ball E a n) ≤ volume q n := by
 induction n with
 | zero => exact Nat.le_of_eq (unique u a rfl (fun _ h => h))
 | succ n ih =>
   let R := ball E a n
   let U := ball E a (n+1)
   let G := fun t : V × V => R t.1 ∧ (E t.1 t.2 ∨ t.2=t.1)
   have hit (v : Subtype U) : ∃ i,G (i,v.val) := by
     rcases v.property with r|⟨i,m,f⟩
     · exact ⟨_,r,.inr rfl⟩
     exact ⟨i,m,.inl f⟩
   have le : card u U ≤ card (grid u u) G := by
     apply compare _ _ (fun v => ⟨(choose (hit v),v.val),choose_spec (hit v)⟩)
     intro i j e;exact Subtype.ext (congrArg (fun z : Subtype G => z.val.2) e)
   have cnt : card (grid u u) G ≤ card u R*(q+1) := by
     rw [pairCount]
     change _ ≤ number u.xs R * _
     generalize u.xs=xs
     induction xs with
     | nil => simp [mass,number]
     | cons v xs h =>
       rw [mass,step,Nat.add_mul]
       by_cases r : R v
       · have w : card u (fun j => G (v,j)) ≤ deg u.xs E (fun _ => True) v+1 :=
           single u.nd v (fun j m => m.2.imp_left (fun t => ⟨t,trivial⟩))
         rw [if_pos r,Nat.one_mul];have := cap v;omega
       rw [empty u (p:=fun j => G (v,j)) (fun _ t => r t.1),if_neg r,Nat.zero_mul];omega
   apply Nat.le_trans le
   apply Nat.le_trans cnt
   rw [volume,Nat.add_comm,Nat.mul_add,Nat.mul_one]
   exact Nat.add_le_add ih (Nat.mul_le_mul_right q ih)
theorem boundedOrder (T : Tree E) (q3 : 3≤q) (h : Feasible u E q K (fun _ => True)) :
 u.xs.length ≤ volume q K := by
 obtain ⟨v,_⟩ := h.2.1
 have all (i) : ball E v K i := by
   obtain ⟨F,n,p⟩ := paths T v i
   obtain ⟨b,_,_,c,_⟩ := routeBounds u T p
   have t := h.2.2.2 F ⟨b.1,b.2.1,fun j f => by have := b.2.2 j f;omega⟩ (fun _ _ => trivial)
   have l : n≤K := by omega
   have up (m) (z : n≤m) : ball E v m i := by
     induction m with
     | zero => rw [←show n=0 by omega];exact (inBall T p).1
     | succ m ih =>
       by_cases e : n=m+1
       · rw [←e]; exact (inBall T p).1
       exact .inl (ih (by omega))
   exact up K l
 have eq : ball E v K=fun _ => True := funext fun i => propext ⟨fun _ => trivial,fun _ => all i⟩
 have w := ballBound u v (fun i => h.2.2.1 i trivial) K
 rw [eq] at w
 have z : card u (fun _ => True)=u.xs.length := by simp [card,number]
 exact Nat.le_trans (Nat.le_of_eq z.symm) w
def Candidate (q K n : Nat) : Prop :=
 ∃ (V : Type) (u : Universe V) (E : V → V → Prop), Tree E ∧
 Feasible u E q K (fun _ => True) ∧ u.xs.length=n
def Largest (q K N : Nat) := Candidate q K N ∧ ∀ n,Candidate q K n → n≤N
theorem existsLargest (q3 : 3≤q) (k : 1≤K) : ∃ N,Largest q K N := by
 let a : Universe Unit := ⟨[()],by simp,fun i => by simp⟩
 let R : Unit → Unit → Prop := fun _ _ => False
 have t : Tree R := by
   refine ⟨fun _ _ h => h,fun _ h => h,fun _ _ _ _ _ _ => rfl,?_⟩
   rintro S ⟨_x,h⟩ ⟨_y,l⟩;exact False.elim (l h)
 have s : Feasible a R q K (fun _ => True) := by
   refine ⟨connected t,⟨(),trivial⟩,?_,?_⟩
   · intro v _
     have z : deg a.xs R (fun _ => True) v=0 := empty a (fun _ h => h.1)
     omega
   intro B _ _
   exact Nat.le_trans (List.length_filter_le _ _) k
 have count (n) (h : Candidate q K n) : n≤volume q K := by
   obtain ⟨_,_,_,w,r,rfl⟩ := h;exact boundedOrder w q3 r
 obtain ⟨m,b,e⟩ := Extremal.boundedMax (Candidate q K) (volume q K)
   ⟨_,boundedOrder t q3 s,Unit,a,R,t,s,rfl⟩
 exact ⟨m,b,fun i h => e i (count i h) h⟩
def Budget (w : Universe C) (K : Nat) (E : V → V → Prop) (loc : P → V) :=
 express (relation E loc : (P → C) → Prop) (small ((w.xs.length-2)*K+2))
theorem upperWord (u : Universe V) (w : Universe C) (z : Universe P) (T : Tree E)
 (a : C) (rich : Rich C) (q3 : 3≤w.xs.length) {N : Nat} (g : Largest w.xs.length K N)
 {loc : P → V} (d : Budget w K E loc) {x : P → C} {S : P → Prop} (h : Prime E loc x S) :
 card z S≤(w.xs.length-2)*N+2 := by
 obtain ⟨F,f,e⟩ := reduce u w z T a rich q3 K d h
 obtain ⟨t,b⟩ := induced T f
 have l := g.2 (card u F) ⟨_,cut u F,subE E F,t,b,cutLength u F⟩
 rw [e];exact Nat.add_le_add_right (Nat.mul_le_mul_left _ l) _
theorem attainWord (w : Universe C) (a : C) (rich : Rich C) (q3 : 3≤w.xs.length)
 {N : Nat} (g : Largest w.xs.length K N) :
 ∃ (V P : Type) (u : Universe V) (z : Universe P) (E : V → V → Prop) (loc : P → V)
    (x : P → C) (S : P → Prop), Tree E ∧ Original u E w.xs.length (ports z loc) ∧
    Budget w K E loc ∧ Prime E loc x S ∧ card z S=(w.xs.length-2)*N+2 := by
 obtain ⟨V,u,E,t,f,e⟩ := g.1
 obtain ⟨P,z,loc,o⟩ := originalPorts u (fun i => f.2.2.1 i trivial)
 obtain ⟨v,_⟩ := f.2.1
 obtain ⟨x,S,b,h⟩ := fullSize u w z t a q3 loc v o
 refine ⟨V,P,u,z,E,loc,x,S,t,o,?_,b,by rw [h,e]⟩
 apply (treeWidth u w z t a rich q3 loc o _).mpr
 intro B l
 exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (f.2.2.2 B l (fun _ _ => trivial))) _
end Census
