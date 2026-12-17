import ForestDP
namespace Extremal
open Host Classical
variable {b K : Nat}
def replaceAt {α : Type} (x : Nat → α) (j : Nat) (v : α) (i : Nat) :=
 if i=j then v else x i
theorem changeSum (x y : Nat → Nat) (n j : Nat) (hj : j<n)
 (e : ∀ i, i<n → i≠j → x i=y i) :
 total x n + y j = total y n + x j := by
 induction n with
 | zero => omega
 | succ n ih =>
   rw [total,total]
   by_cases h : j=n
   · subst j
     have s : total x n = total y n := by
       apply Nat.le_antisymm <;> apply monotone <;> intro i hi <;>
         rw [e i (by omega) (by omega)] <;> omega
     omega
   have := ih (by omega) (fun i hi => e i (by omega))
   rw [e n (by omega) (Ne.symm h)]; omega
def Cut (K : Nat) (p t : Host b) :=
 Fits K p ∧ Fits K t ∧ ∃ r s, Peak p r ∧ Peak t s ∧ r+s≤K
theorem turn {p t : Host b} (h : Cut K p t) : Cut K t p := by
 obtain ⟨a,c,r,s,u,v,e⟩ := h
 exact ⟨c,a,s,r,v,u,by omega⟩
theorem uniquePeak {t : Host b} {s u} (p : Peak t s) (h : Peak t u) : s=u :=
 Nat.le_antisymm (h.2 _ p.1) (p.2 _ h.1)
def View (K : Nat) (p : Host b) (t : Nat → Host b) (r : Nat) (x : Nat → Nat) :=
 Fits K p ∧ Peak p r ∧ (∀ i, i<b+1 → Fits K (t i) ∧ Peak (t i) (x i)) ∧
 1+total x (b+1) ≤ K ∧ (∀ i, i<b+1 → 1+total x (b+1)+r ≤ K+x i)
theorem view {p : Host b} {t : Nat → Host b} :
 Cut K p (node t) ↔ ∃ r x, View K p t r x := by
 constructor
 · rintro ⟨a,h,r,s,u,v,e⟩
   have sub (i) (hi : i<b+1) : Fits K (t i) := fun _ q => h _ (.down hi q)
   let x (i : Nat) := if z : i<b+1 then choose (forward _ (sub i z)) else 0
   have spec (i) (hi : i<b+1) : Peak (t i) (x i) := by
     simp only [x,dif_pos hi]; exact (choose_spec (forward _ (sub i hi))).1
   obtain ⟨j,hj,l⟩ := least x b
   have c := component (f:=x) hj
   have g := glue (K:=K) spec hj l (s:=1+total x (b+1)-x j) (by omega)
   have := uniquePeak v g.1
   refine ⟨r,x,a,u,fun i hi => ⟨sub i hi,spec i hi⟩,
     h _ (.here x (fun i hi => (spec i hi).1)),?_⟩
   intro i hi; have := l i hi; omega
 rintro ⟨r,x,a,u,kids,d,e⟩
 obtain ⟨j,hj,l⟩ := least x b
 have c := component (f:=x) hj
 have g := glue (K:=K) (t:=t) (fun i hi => (kids i hi).2) hj l
   (s:=1+total x (b+1)-x j) (by omega)
 have := e j hj
 exact ⟨a,g.2.mpr ⟨fun i hi => (kids i hi).1,by omega⟩,r,_,u,g.1,by omega⟩
theorem pivot {p : Host b} {t : Nat → Host b} {j : Nat} (hj : j<b+1)
 (h : Cut K p (node t)) :
 Cut K (node (replaceAt t j p)) (t j) ∧
 size (node (replaceAt t j p))+size (t j)=size p+size (node t) := by
 obtain ⟨r,x,a,u,kids,d,e⟩ := view.mp h
 let y := replaceAt x j r
 have z : y j=r := by simp [y,replaceAt]
 have m := changeSum x y _ _ hj (fun i _ ne => by simp [y,replaceAt,ne])
 constructor
 · apply turn
   apply view.mpr
   refine ⟨x j,y,(kids j hj).1,(kids j hj).2,?_,?_,?_⟩
   · intro i hi
     by_cases ne : i=j
     · subst i; simp [replaceAt,z,a,u]
     simpa [y,replaceAt,ne] using kids i hi
   · have := e j hj; omega
   intro i hi
   by_cases ne : i=j
   · subst i; omega
   have := e i hi
   have : y i=x i := by simp [y,replaceAt,ne]
   omega
 rw [size,size]
 have g := changeSum (fun i => size (t i)) (fun i => size (replaceAt t j p i))
   _ _ hj (fun i _ ne => by simp [replaceAt,ne])
 dsimp only at g
 rw [show replaceAt t j p j=p by simp [replaceAt]] at g
 omega
theorem emptyPeak : Peak (nil : Host b) 0 := by
 refine ⟨.skip _,?_⟩; intro i h; cases h; omega
def leaf (b : Nat) : Host b := node (fun _ => nil)
theorem zeros (n : Nat) : total (fun _ => 0) n=0 := by
 induction n <;> simp_all [total]
theorem leafSize : size (leaf b)=1 := by simp [leaf,size,zeros]
theorem leafPeak : Peak (leaf b) 1 :=
 (glue (K:=1) (t:=fun _ => nil) (x:=fun _ => 0) (fun _ _ => emptyPeak)
  (j:=0) (by omega) (fun _ _ => Nat.le_refl 0) (by rw [zeros])).1
theorem startCut {t : Host b} (k : 0<K) (h : Whole K t) : Cut K (leaf b) t := by
 obtain ⟨s,p,_⟩ := forward t h.1
 have g := glue (K:=K) (t:=fun _ : Nat => (nil : Host b)) (x:=fun _ => 0)
   (s:=1) (fun _ _ => emptyPeak) (j:=0) (by omega) (fun _ _ => Nat.le_refl 0) (by rw [zeros])
 exact ⟨g.2.mpr ⟨(fun _ _ _ m => by cases m),k⟩,h.1,1,s,leafPeak,p,h.2 _ p.1⟩
inductive Walk : Host b → Host b → Host b → Host b → Prop where
 | stop (p t) : Walk p t p t
 | next {p t a c} {j : Nat} (hj : j<b+1)
   (more : Walk (node (replaceAt t j p)) (t j) a c) : Walk p (node t) a c
def Central (K : Nat) (p : Host b) (t : Nat → Host b) :=
 ∃ r x, View K p t r x ∧ 2*r≤K ∧ ∀ i, i<b+1 → 2*x i≤K
theorem descend (t p : Host b) (h : Cut K p t)
 (light : ∀ r, Peak p r → 2*r≤K) (nz : t≠nil) :
 ∃ a u, Walk p t a (node u) ∧ Central K a u ∧ size a+size (node u)=size p+size t := by
 induction t generalizing p with
 | nil => contradiction
 | node t ih =>
   obtain ⟨r,x,v⟩ := view.mp h
   by_cases l : ∀ i, i<b+1 → 2*x i≤K
   · exact ⟨p,t,.stop _ _,⟨r,x,v,light r v.2.1,l⟩,rfl⟩
   have ex : ∃ j, j<b+1 ∧ K<2*x j := by
     apply byContradiction; intro no; apply l; intro j hj
     exact Nat.le_of_not_lt (fun g => no ⟨j,hj,g⟩)
   obtain ⟨j,hj,g⟩ := ex
   have u := (v.2.2.1 j hj).2
   obtain ⟨c,e⟩ := pivot hj h
   obtain ⟨_,_,w,z,hw,hz,m⟩ := c
   have := uniquePeak hz u
   have ne : t j ≠ nil := by
     intro eq; rw [eq] at u; have := uniquePeak u emptyPeak; omega
   obtain ⟨a,f,o,best,bound⟩ := ih j _ (pivot hj h).1
     (fun _ y => by have := uniquePeak hw y; omega) ne
   exact ⟨a,f,.next hj o,best,bound.trans e⟩
theorem center {t : Host b} (k : 0<K) (h : Whole K t) :
 ∃ a u, (Walk (leaf b) t a (node u) ∨ Walk t (leaf b) a (node u)) ∧
 Central K a u ∧ size a+size (node u)=1+size t := by
 have c := startCut k h
 obtain ⟨s,p,_⟩ := forward t h.1
 by_cases l : 2*s≤K
 · obtain ⟨a,u,w,z,e⟩ := descend (leaf b) t (turn c)
     (fun _ hp => by have := uniquePeak hp p; omega) (by unfold leaf; simp)
   rw [leafSize] at e
   exact ⟨a,u,.inr w,z,by omega⟩
 have := h.2 _ p.1
 have ne : t≠nil := by
   intro g; rw [g] at p; have := uniquePeak p emptyPeak; omega
 obtain ⟨a,u,w,z,e⟩ := descend t _ c
   (fun _ hp => by have := uniquePeak hp leafPeak; omega) ne
 rw [leafSize] at e
 exact ⟨a,u,.inl w,z,e⟩
theorem recover (t p : Host b) (h : Cut K p t) (ne : t≠nil) :
 ∃ v : Host b, Whole K v ∧ 1+size v=size p+size t := by
 induction t generalizing p with
 | nil => contradiction
 | node t ih =>
   by_cases z : ∃ j, j<b+1 ∧ t j≠nil
   · obtain ⟨j,hj,f⟩ := z
     obtain ⟨c,e⟩ := pivot hj h
     obtain ⟨v,w,g⟩ := ih j _ c f
     exact ⟨v,w,g.trans e⟩
   have all (i : Nat) (hi : i<b+1) : t i=nil := by
     apply byContradiction; intro g; exact z ⟨i,hi,g⟩
   have sm : total (fun i => size (t i)) (b+1)=0 := by
     apply Nat.eq_zero_of_le_zero
     rw [←zeros (b+1)]
     apply monotone
     intro i hi
     rw [all i hi]; exact Nat.le_refl _
   obtain ⟨a,_,r,s,u,v,m⟩ := h
   have one : Take (node t) (1+total (fun _ => 0) (b+1)) :=
     .join _ (fun _ _ => .skip _) ⟨0,by omega,rfl⟩
   have := v.2 _ one
   rw [zeros] at this
   refine ⟨p,(restore u).mpr ⟨a,by omega⟩,?_⟩
   rw [size,sm]; omega
theorem exactCenter (k : 0<K) (m : Nat) :
 (∃ t : Host b, Whole K t ∧ 1+size t=m) ↔
 (∃ (p : Host b) (t : Nat → Host b), Central K p t ∧ size p+size (node t)=m) := by
 constructor
 · rintro ⟨t,h,rfl⟩
   obtain ⟨a,u,_,c,e⟩ := center k h
   exact ⟨a,u,c,e⟩
 rintro ⟨p,t,⟨r,x,v,_,_⟩,rfl⟩
 exact recover (node t) p (view.mpr ⟨r,x,v⟩) (by simp)
end Extremal
