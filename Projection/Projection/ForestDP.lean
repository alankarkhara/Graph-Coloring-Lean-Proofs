import Extremal
open Classical
namespace Extremal
set_option maxHeartbeats 800000
-- Only indices 0 through b are child slots. Empty slots pad smaller arities.
inductive Host (b : Nat) where
| nil
| node (children : Nat → Host b)
open Host
variable {b K s m : Nat}
def size : Host b → Nat
| nil => 0
| node t => 1 + total (fun i => size (t i)) (b+1)
-- A connected selection attached to the incoming edge may omit the whole branch.
-- A nonempty selection must take the root and leave at least one child slot unused.
inductive Take : Host b → Nat → Prop where
| skip (t) : Take t 0
| join {t : Nat → Host b} (y : Nat → Nat)
    (kids : ∀ i, i<b+1 → Take (t i) (y i))
    (gap : ∃ i, i<b+1 ∧ y i=0) : Take (node t) (1+total y (b+1))
-- A free connected selection either has its top here or lies in one child.
inductive Inside : Host b → Nat → Prop where
| here {t : Nat → Host b} (y : Nat → Nat)
    (kids : ∀ i, i<b+1 → Take (t i) (y i)) : Inside (node t) (1+total y (b+1))
| down {t : Nat → Host b} {i a : Nat} (h : i<b+1) (sub : Inside (t i) a) :
    Inside (node t) a
def Fits (K : Nat) (t : Host b) := ∀ a, Inside t a → a≤K
def Peak (t : Host b) (s : Nat) := Take t s ∧ ∀ a, Take t a → a≤s
theorem shift (x : Nat → Nat) (n : Nat) :
 total x (n+1) = x 0 + total (fun i => x (i+1)) n := by
 induction n with
 | zero => simp [total]
 | succ n ih => rw [total,ih,total]; omega
theorem slack {x y : Nat → Nat} {j n : Nat}
 (h : ∀ i, i<n → y i ≤ x i) (hj : j<n) :
 total y n + x j ≤ total x n + y j := by
 induction n with
 | zero => omega
 | succ n ih =>
   rw [total,total]
   have u : ∀ i, i<n → y i ≤ x i := fun i a => h i (by omega)
   by_cases e : j=n
   · subst j; have := monotone u; omega
   have := ih u (by omega)
   have := h n (by omega)
   omega
def swap (j i : Nat) := if i=0 then j else if i=j then 0 else i
theorem swaps (j i : Nat) : swap j (swap j i)=i := by
 unfold swap; split <;> simp_all <;> split <;> simp_all
theorem rangeSwap {i j n : Nat} (hj : j<n) (hi : i<n) : swap j i<n := by
 unfold swap; (repeat' split) <;> omega
theorem sumSwap (x : Nat → Nat) (j n : Nat) (h : j<n) :
 total (fun i => x (swap j i)) n = total x n := by
 have aux (k : Nat) (hk : 0<k) (le : k≤j) :
     total (fun i => x (swap j i)) k + x 0 = total x k + x j := by
   induction k with
   | zero => omega
   | succ k ih =>
     rw [total,total]
     by_cases e : k=0
     · subst k; simp [swap,total,Nat.add_comm]
     have := ih (by omega) (by omega)
     rw [show swap j k=k by simp [swap,e,show k≠j by omega]]
     omega
 induction n with
 | zero => omega
 | succ n ih =>
   rw [total,total]
   by_cases e : n=j
   · subst n
     by_cases z : j=0
     · subst j; simp [swap,total]
     have := aux j (by omega) (by omega)
     simpa [swap,z] using this
   rw [ih (by omega),show swap j n=n by simp [swap,e,show n≠0 by omega]]
theorem least (x : Nat → Nat) (b : Nat) :
 ∃ j, j<b+1 ∧ ∀ i, i<b+1 → x j≤x i := by
 induction b with
 | zero => exact ⟨0,by omega,fun i hi => by rw [show i=0 by omega]; omega⟩
 | succ b ih =>
   obtain ⟨j,h,u⟩ := ih
   by_cases a : x j≤x (b+1)
   · refine ⟨j,by omega,?_⟩
     intro i hi; by_cases e : i=b+1
     · exact e.symm ▸ a
     exact u i (by omega)
   refine ⟨b+1,by omega,?_⟩
   intro i hi; by_cases e : i=b+1
   · rw [e]; omega
   have := u i (by omega); omega
theorem glue {t : Nat → Host b} {x : Nat → Nat} {j : Nat}
 (kids : ∀ i, i<b+1 → Peak (t i) (x i))
 (hj : j<b+1) (low : ∀ i, i<b+1 → x j≤x i)
 (eq : s+x j=1+total x (b+1)) :
 Peak (node t) s ∧ (Fits K (node t) ↔ (∀ i, i<b+1 → Fits K (t i)) ∧ s+x j≤K) := by
 let y := fun i => if i=j then 0 else x i
 have hy (n : Nat) (h : j<n) : total y n+x j=total x n := by
   induction n with
   | zero => omega
   | succ n ih =>
     rw [total,total]
     by_cases e : n=j
     · subst n
       have same : total y j = total x j := by
         apply Nat.le_antisymm <;> apply monotone <;> intro i hi <;> simp [y,show i≠j by omega]
       simp [same,y]
     have := ih (by omega)
     rw [show y n=x n by simp [y,e]]; omega
 refine ⟨⟨?_,?_⟩,?_,?_⟩
 · have := hy _ hj
   rw [show s=1+total y (b+1) by omega]
   refine Take.join y ?_ ⟨j,hj,by simp [y]⟩
   intro i hi
   dsimp [y]; split
   · exact .skip _
   exact (kids i hi).1
 · intro a h
   cases h with
   | skip => omega
   | join z hs gap =>
     obtain ⟨r,hr,u⟩ := gap
     have := slack (x:=x) (y:=z) (fun i hi => (kids i hi).2 _ (hs i hi)) hr
     have := low r hr
     omega
 · intro h
   rw [eq]
   exact ⟨fun i hi a p => h _ (.down hi p),h _ (.here x (fun i hi => (kids i hi).1))⟩
 · rintro ⟨h,u⟩ a p
   cases p with
   | here z l =>
     have := monotone (g:=x) (f:=z) (n:=b+1) (fun i hi => (kids i hi).2 _ (l i hi))
     omega
   | down hi sub => exact h _ hi _ sub
theorem forward (t : Host b) (h : Fits K t) :
 ∃ s, Peak t s ∧ Realizes b K s (size t) := by
 induction t with
 | nil =>
   refine ⟨0,⟨.skip _,?_⟩,.empty⟩
   intro a p; cases p; omega
 | node t ih =>
   have sub (i) (hi : i<b+1) : Fits K (t i) := fun _ p => h _ (.down hi p)
   let x (i : Nat) := if u : i<b+1 then choose (ih i (sub i u)) else 0
   have spec (i) (hi : i<b+1) : Peak (t i) (x i) ∧ Realizes b K (x i) (size (t i)) := by
     simp only [x,dif_pos hi]; exact choose_spec (ih i (sub i hi))
   obtain ⟨j,hj,low⟩ := least x b
   let z := fun i => x (swap j i)
   let s := 1+total (fun i => z (i+1)) b
   have eq : s+x j=1+total x (b+1) := by
     have e : total z (b+1)=total x (b+1) := sumSwap x j _ hj
     rw [shift] at e
     have z0 : z 0=x j := by simp [z,swap]
     dsimp [s]; omega
   have g := glue (K:=K) (t:=t) (fun i hi => (spec i hi).1) hj low eq
   refine ⟨s,g.1,?_⟩
   have a : Allowed b K s z := by
     refine ⟨?_,rfl,?_⟩
     · intro i hi
       change x j ≤ x (swap j (i+1))
       exact low _ (rangeSwap hj (by omega))
     exact (g.2.mp h).2
   rw [size,←sumSwap (fun i => size (t i)) j _ hj]
   exact .grow z (fun i => size (t (swap j i))) a (fun _ hi => (spec _ (rangeSwap hj hi)).2)
theorem backward (h : Realizes b K s m) :
 ∃ t : Host b, Fits K t ∧ Peak t s ∧ size t=m := by
 induction h with
 | empty =>
   refine ⟨nil,?_,⟨.skip _,?_⟩,rfl⟩
   · intro a p; cases p
   intro a p; cases p; omega
 | @grow s x n a _ ih =>
   let t (i : Nat) := if hi : i<b+1 then choose (ih i hi) else nil
   have spec (i) (hi : i<b+1) : Fits K (t i) ∧ Peak (t i) (x i) ∧ size (t i)=n i := by
     simp only [t,dif_pos hi]; exact choose_spec (ih i hi)
   have low (i : Nat) (hi : i<b+1) : x 0 ≤ x i := by
     cases i with
     | zero => omega
     | succ i => exact a.low i (by omega)
   have eq : s+x 0=1+total x (b+1) := by rw [shift,a.root]; omega
   have g := glue (K:=K) (t:=t) (fun i hi => (spec i hi).2.1) (by omega) low eq
   refine ⟨node t,g.2.mpr ⟨fun i hi => (spec i hi).1,a.cap⟩,g.1,?_⟩
   rw [size]
   congr 1
   apply Nat.le_antisymm <;> apply monotone <;> intro i hi <;> rw [(spec i hi).2.2] <;> omega
theorem correspondence :
 Realizes b K s m ↔ ∃ t : Host b, Fits K t ∧ Peak t s ∧ size t=m := by
 refine ⟨backward,?_⟩
 rintro ⟨t,h,p,rfl⟩
 obtain ⟨u,e,r⟩ := forward t h
 rw [Nat.le_antisymm (e.2 _ p.1) (p.2 _ e.1)]
 exact r
-- Restoring a distinguished leaf also covers the singleton (nil).
def Whole (K : Nat) (t : Host b) :=
 Fits K t ∧ ∀ a, Take t a → 1+a≤K
theorem restore {t : Host b} (p : Peak t s) :
 Whole K t ↔ Fits K t ∧ s<K := by
 constructor
 · intro h; have := h.2 _ p.1; exact ⟨h.1,by omega⟩
 rintro ⟨a,u⟩
 exact ⟨a,fun i h => by have := p.2 i h; omega⟩
theorem recurrence (pos : 0<b) (k : 0<K) :
 ∃ (F : Nat → Nat) (M : Nat), Table b K F ∧
 (∀ s, s≤K → (∃ t : Host b, Fits K t ∧ Peak t s ∧ size t=F s) ∧
   ∀ t : Host b, Fits K t → Peak t s → size t≤F s) ∧
 (∀ s, s<K → F s≤M) ∧ (∃ s, s<K ∧ F s=M) ∧
 (∀ t : Host b, Whole K t → 1+size t ≤ 1+M) ∧
 (∃ t : Host b, Whole K t ∧ 1+size t=1+M) := by
 obtain ⟨F,tbl⟩ := optimalTable (K:=K) pos
 let P := fun v => ∃ s, s<K ∧ F s=v
 obtain ⟨M,hit,bd⟩ := boundedMax P (total F K) ⟨F 0,component k,0,k,rfl⟩
 have high : ∀ s, s<K → F s≤M := fun s hs => bd _ (component hs) ⟨s,hs,rfl⟩
 refine ⟨F,M,tbl,?_,high,hit,?_,?_⟩
 · intro s hs
   exact ⟨backward (attainable pos tbl s hs),fun t h p =>
     upperBound tbl (correspondence.mpr ⟨t,h,p,rfl⟩)⟩
 · intro t w
   obtain ⟨s,p,h⟩ := forward t w.1
   have := high s ((restore p).mp w).2
   have := upperBound tbl h
   omega
 obtain ⟨s,hs,e⟩ := hit
 obtain ⟨t,h,p,u⟩ := backward (attainable pos tbl s (by omega))
 exact ⟨t,(restore p).mpr ⟨h,hs⟩,by omega⟩
end Extremal

namespace Extremal
open Host
variable {b s a : Nat}
-- Any free selection of a vertices supplies an attached witness of at least (a+1)/2.
theorem half (pos : 0<b) {t : Host b} (h : Inside t a) :
 ∃ u, Take t u ∧ a+1 ≤ 2*u := by
 induction h with
 | @here t y kids =>
   let z := fun i => if i=0 then 0 else y i
   let w := fun i => if i=0 then y i else 0
   have add (n) : total z n + total w n = total y n := by
     induction n with
     | zero => rfl
     | succ i ih =>
       rw [total,total,total]
       have e : z i + w i=y i := by simp [z,w]; split <;> simp_all
       omega
   have l : Take (node t) (1+total z (b+1)) := by
     refine .join z ?_ ⟨0,by omega,rfl⟩
     intro i hi; dsimp [z]; split
     · exact .skip _
     exact kids i hi
   have r : Take (node t) (1+total w (b+1)) := by
     refine .join w ?_ ⟨1,by omega,rfl⟩
     intro i hi; dsimp [w]; split
     · exact kids i hi
     exact .skip _
   have := add (b+1)
   by_cases u : total w (b+1) ≤ total z (b+1)
   · exact ⟨_,l,by omega⟩
   exact ⟨_,r,by omega⟩
 | @down t i a hi _ ih =>
   obtain ⟨v,p,hv⟩ := ih
   let z := fun j => if j=i then v else 0
   have g : ∃ j, j<b+1 ∧ z j=0 := by
     by_cases e : i=0
     · exact ⟨1,by omega,by simp [z,e]⟩
     exact ⟨0,by omega,by simp [z,Ne.symm e]⟩
   refine ⟨_,Take.join z ?_ g,?_⟩
   · intro j hj
     by_cases e : j=i
     · subst j; simpa [z] using p
     rw [show z j=0 by simp [z,e]]
     exact .skip _
   have u := component (f:=z) hi
   rw [show z i=v by simp [z]] at u
   omega
theorem centerCap (pos : 0<b) {t : Host b} (p : Peak t s) (h : Inside t a) :
 a+1≤2*s := by
 obtain ⟨u,v,e⟩ := half pos h
 have := p.2 _ v
 omega
end Extremal
