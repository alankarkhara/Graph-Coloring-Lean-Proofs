import Splits
namespace Extremal
open Host
variable {b K M : Nat} {A : Nat → Nat}
def prepend {α : Type} (p : α) (t : Nat → α) : Nat → α
| 0 => p
| i+1 => t i
def OrderMax (b K M : Nat) :=
 (∀ t : Host b, Whole K t → 1+size t≤M) ∧ (∃ t : Host b, Whole K t ∧ 1+size t=M)
theorem getMax (pos : 0<b) (k : 0<K) : ∃ M, OrderMax b K M := by
 obtain ⟨_,m,_,_,_,_,g⟩ := recurrence pos k
 exact ⟨1+m,g⟩
theorem encodeCenter {p : Host b} {t} (h : Central K p t) :
 ∃ x, MatchPeaks (b+1) (prepend p t) x ∧ Legal (b+1) (K/2) K x := by
 obtain ⟨r,x,⟨_,u,c,a,g⟩,l,w⟩ := h
 refine ⟨prepend r x,?_,?_,?_⟩
 · intro i hi; cases i with
   | zero => exact u
   | succ i => exact (c i (by omega)).2
 · intro i hi; cases i with
   | zero => simp [prepend];omega
   | succ i => have := w i (by omega);simp [prepend];omega
 intro i hi;rw [shift]; change 1+(r+total x (b+1))≤K+prepend r x i
 cases i with
 | zero => simp only [prepend];omega
 | succ i => have := g i (by omega);simp only [prepend];omega
theorem decodeCenter (pos : 0<b) {t : Nat → Host b} {x}
 (m : MatchPeaks (b+1) t x) (l : Legal (b+1) (K/2) K x) :
 Central K (t 0) (fun i => t (i+1)) := by
 have h (i) (hi : i<b+1+1) : 2*x i≤K := by have := l.1 i hi;omega
 have f (i) (hi : i<b+1+1) : Fits K (t i) := by
   intro a p;have := centerCap pos (m i hi) p;have := h i hi;omega
 refine ⟨x 0,fun i => x (i+1),⟨f 0 (by omega),m 0 (by omega),
   fun i hi => ⟨f _ (by omega),m _ (by omega)⟩,?_,?_⟩,h 0 (by omega),fun i hi => h _ (by omega)⟩
 · have z := l.2 0 (by omega); rw [shift] at z;omega
 intro i hi;have z := l.2 (i+1) (by omega);rw [shift] at z;dsimp only;omega
theorem costRoot (t : Nat → Host b) :
 Cost (b+1) t=size (t 0)+size (node (fun i => t (i+1))) := by
 unfold Cost;rw [size,shift];omega
theorem prepCost (p : Host b) (t : Nat → Host b) :
 Cost (b+1) (prepend p t)=size p+size (node t) := costRoot _
theorem centerUpper (pos : 0<b) (o : Opt b A) (g : OrderMax b K M)
 {x} (l : Legal (b+1) (K/2) K x) : value (b+1) A x≤M := by
 obtain ⟨t,h,i⟩ := populate o (b+1) x
 obtain ⟨r,y,v,_,_⟩ := decodeCenter pos h l
 obtain ⟨a,w,e⟩ := recover _ _ (view.mpr ⟨r,y,v⟩) (by simp)
 rw [←(costBound o h).2.mpr i,costRoot,←e]
 exact g.1 _ w
theorem centerMax (pos : 0<b) (o : Opt b A) (g : OrderMax b K M)
 {p : Host b} {t} (h : Central K p t) (e : size p+size (node t)=M) :
 ∃ x, MatchPeaks (b+1) (prepend p t) x ∧ Ideal (b+1) A (prepend p t) x ∧
 Wins (b+1) (K/2) K A x ∧ value (b+1) A x=M := by
 obtain ⟨x,u,l⟩ := encodeCenter h
 have c := costBound o u
 have a := (prepCost p t).trans e
 have eq := Nat.le_antisymm (centerUpper pos o g l) (a ▸ c.1 : M≤value (b+1) A x)
 have best : ∀ y, Legal (b+1) (K/2) K y → value (b+1) A y≤value (b+1) A x :=
   fun _ v => by rw [eq];exact centerUpper pos o g v
 have s := saturate (increase pos o) (by omega) l best
 have d := duplicate (increase pos o) (by omega) l s (fun y z _ => best y z)
 exact ⟨x,u,c.2.mp (a.trans eq.symm),⟨d,fun y z => best y z.1⟩,eq⟩
theorem centerHit (pos : 0<b) (k : 0<K) (o : Opt b A) (g : OrderMax b K M) :
 ∃ x, Tight (b+1) (K/2) K x ∧ value (b+1) A x=M := by
 obtain ⟨p,t,h,e⟩ := (exactCenter k M).mp g.2
 obtain ⟨x,_,_,w,z⟩ := centerMax pos o g h e
 exact ⟨x,w.1,z⟩
theorem assemble (pos : 0<b) (k : 0<K) (o : Opt b A) (g : OrderMax b K M)
 {t : Nat → Host b} {x} (u : MatchPeaks (b+1) t x) (i : Ideal (b+1) A t x)
 (w : Wins (b+1) (K/2) K A x) :
 Central K (t 0) (fun j => t (j+1)) ∧ Cost (b+1) t=M := by
 obtain ⟨y,v,e⟩ := centerHit pos k o g
 refine ⟨decodeCenter pos u w.1.1,?_⟩
 rw [(costBound o u).2.mpr i]
 exact Nat.le_antisymm (centerUpper pos o g w.1.1) (e ▸ w.2 y v)
theorem allTrees (pos : 0<b) (k : 0<K) (o : Opt b A) (g : OrderMax b K M)
 {t : Host b} (h : Whole K t) (e : 1+size t=M) :
 ∃ p u x, (Walk (leaf b) t p (node u) ∨ Walk t (leaf b) p (node u)) ∧
 Central K p u ∧ MatchPeaks (b+1) (prepend p u) x ∧ Ideal (b+1) A (prepend p u) x ∧
 Wins (b+1) (K/2) K A x ∧ value (b+1) A x=M := by
 obtain ⟨p,u,w,c,a⟩ := center k h
 obtain ⟨x,d⟩ := centerMax pos o g c (a.trans e)
 exact ⟨p,u,x,w,c,d⟩
end Extremal
