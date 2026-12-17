import Pivot
open Classical
namespace Extremal
open Host
variable {b n H K s : Nat} {A : Nat → Nat}
def Opt (b : Nat) (A : Nat → Nat) := ∀ s,
 (∃ t : Host b, Peak t s ∧ size t=A s) ∧ ∀ t : Host b, Peak t s → size t≤A s
theorem optExists (pos : b>0) : ∃ A, Opt b A := by
 have one (s : Nat) : ∃ m, (∃ t : Host b, Peak t s ∧ size t=m) ∧
     ∀ t : Host b, Peak t s → size t≤m := by
   obtain ⟨F,_,_,c,_⟩ := recurrence pos (K:=2*s+1) (by omega)
   obtain ⟨⟨t,_,p,e⟩,g⟩ := c s (by omega)
   refine ⟨_,⟨t,p,e⟩,fun u h => g u ?_ h⟩
   intro a v; have := centerCap pos h v; omega
 exact ⟨fun s => choose (one s),fun s => choose_spec (one s)⟩
theorem increase (pos : b>0) (o : Opt b A) (s : Nat) : A s<A (s+1) := by
 obtain ⟨t,p,e⟩ := (o s).1
 let u := fun i : Nat => if i=0 then t else nil
 let x := fun i : Nat => if i=0 then s else 0
 have kids (i) (_ : i<b+1) : Peak (u i) (x i) := by
   dsimp [u,x]; split
   · exact p
   exact emptyPeak
 have z : total x (b+1)=s := by rw [shift]; simp [x,zeros]
 have g := glue (K:=0) kids (j:=1) (s:=s+1) (by omega)
   (fun _ _ => by simp [x]) (by simp [x] at z ⊢;omega)
 have v := (o _).2 _ g.1
 rw [size] at v
 have a := component (f:=fun i => size (u i)) (n:=b+1) (i:=0) (by omega)
 simp only [u,if_pos] at a v
 omega
def Legal (n H K : Nat) (x : Nat → Nat) :=
 (∀ i, i<n+1 → x i≤H) ∧ ∀ i, i<n+1 → 1+total x (n+1)≤K+x i
def Sat (n K : Nat) (x : Nat → Nat) :=
 ∃ j, j<n+1 ∧ 1+total x (n+1)=K+x j
def Tight (n H K : Nat) (x : Nat → Nat) :=
 Legal n H K x ∧ ∃ j i, j<n+1 ∧ i<n+1 ∧ i≠j ∧
 1+total x (n+1)=K+x j ∧ x i=x j
theorem raiseOne {x : Nat → Nat} (inc : ∀ s, A s<A (s+1))
 (l : Legal n H K x) {j} (hj : j<n+1) (u : x j<H)
 (sl : ∀ i, i<n+1 → i≠j → 1+total x (n+1)<K+x i) :
 ∃ y, Legal n H K y ∧ (Sat n K x → Sat n K y) ∧ value n A x<value n A y := by
 let y := replaceAt x j (x j+1)
 have z : y j=x j+1 := by simp [y,replaceAt]
 have f (i) (h : i≠j) : y i=x i := by simp [y,replaceAt,h]
 have g := changeSum y x _ _ hj (fun i _ h => f i h)
 refine ⟨y,⟨?_,?_⟩,?_,?_⟩
 · intro i hi; by_cases e : i=j
   · subst i; omega
   rw [f i e]; exact l.1 i hi
 · intro i hi; by_cases e : i=j
   · subst i; have := l.2 j hj; omega
   rw [f i e]; have := sl i hi e; omega
 · rintro ⟨i,hi,w⟩
   by_cases e : i=j
   · subst i; exact ⟨j,hj,by omega⟩
   have := sl i hi e; omega
 unfold value
 have e := changeSum (fun i => A (y i)) (fun i => A (x i)) _ _ hj (fun i _ h => congrArg A (f i h))
 dsimp only at e
 rw [z] at e
 have := inc (x j)
 omega
theorem duplicate {x : Nat → Nat} (inc : ∀ s, A s<A (s+1)) (hn : 0<n)
 (l : Legal n H K x) (a : Sat n K x)
 (best : ∀ y, Legal n H K y → Sat n K y → value n A y ≤ value n A x) :
 Tight n H K x := by
 obtain ⟨j,hj,e⟩ := a
 refine ⟨l,j,?_⟩
 apply byContradiction; intro no
 have g (i) (hi : i<n+1) (ne : i≠j) : x j<x i := by
   have := l.2 i hi
   have u : x i≠x j := fun v => no ⟨i,hj,hi,ne,e,v⟩
   omega
 have h : x j < H := by
   by_cases z : j=0
   · have := g 1 (by omega) (by omega);have := l.1 1 (by omega); omega
   have := g 0 (by omega) (by omega);have := l.1 0 (by omega);omega
 obtain ⟨y,v,w,r⟩ := raiseOne inc l hj h (fun i hi ne => by have := g i hi ne;omega)
 have := best y v (w ⟨j,hj,e⟩);omega
theorem saturate {x : Nat → Nat} (inc : ∀ s, A s<A (s+1)) (hn : 2≤n)
 (l : Legal n (K/2) K x)
 (best : ∀ y, Legal n (K/2) K y → value n A y ≤ value n A x) : Sat n K x := by
 apply byContradiction; intro no
 have strict (i) (hi : i<n+1) : 1+total x (n+1)<K+x i := by
   have := l.2 i hi
   have g : 1+total x (n+1)≠K+x i := fun e => no ⟨i,hi,e⟩
   omega
 have bound (j) (hj : j<n+1) : K/2 ≤ x j := by
   apply Nat.le_of_not_lt; intro lt
   obtain ⟨y,v,_,r⟩ := raiseOne inc l hj lt (fun i hi _ => strict i hi)
   exact Nat.not_lt_of_le (best y v) r
 have h := strict 0 (by omega)
 rw [shift] at h
 have f := bound 1 (by omega)
 have g := bound 2 (by omega)
 have u : total (fun i => x (i+1)) 2 ≤ total (fun i => x (i+1)) n := by
   generalize (fun i => x (i+1)) = a
   clear h f g bound strict no best l
   induction n with
   | zero => omega
   | succ n ih =>
     by_cases p : n+1=2
     · rw [p];omega
     have := ih (by omega);change total a 2 ≤ total a n + a n ; omega
 simp [total] at u
 omega
def MatchPeaks (n : Nat) (t : Nat → Host b) (x : Nat → Nat) :=
 ∀ i, i<n+1 → Peak (t i) (x i)
def Cost {b} (n : Nat) (t : Nat → Host b) := 1+total (fun i => size (t i)) (n+1)
def Ideal (n : Nat) (A : Nat → Nat) (t : Nat → Host b) (x : Nat → Nat) :=
 ∀ i, i<n+1 → size (t i)=A (x i)
theorem populate (o : Opt b A) (n) (x : Nat → Nat) :
 ∃ t : Nat → Host b, MatchPeaks n t x ∧ Ideal n A t x := by
 let t := fun i => choose (o (x i)).1
 exact ⟨t,fun i _ => (choose_spec (o (x i)).1).1,fun i _ => (choose_spec (o (x i)).1).2⟩
theorem costBound {t : Nat → Host b} {x} (o : Opt b A) (h : MatchPeaks n t x) :
 Cost n t ≤ value n A x ∧ (Cost n t=value n A x ↔ Ideal n A t x) := by
 have le : ∀ i, i<n+1 → size (t i) ≤ A (x i) := fun i hi => (o _).2 _ (h i hi)
 unfold Cost value
 refine ⟨Nat.add_le_add_left (monotone le) _,?_,?_⟩
 · intro e i hi
   have z := slack (y:=fun i => size (t i)) (x:=fun i => A (x i)) le hi
   dsimp only at z; have := le i hi; omega
 intro a
 congr 1
 apply Nat.le_antisymm
 · exact monotone le
 apply monotone;intro i hi; exact Nat.le_of_eq (a i hi).symm
theorem asPeak {t : Nat → Host b} {x} (p : MatchPeaks b t x)
 (l : Legal b s s x) (w : Sat b s x) : Peak (node t) s := by
 obtain ⟨j,hj,e⟩ := w
 exact (glue (K:=0) p hj (fun i hi => by have := l.2 i hi;omega) e.symm).1
theorem unpack (pos : 0<b) {t : Nat → Host b} (p : Peak (node t) s) :
 ∃ x, MatchPeaks b t x ∧ Legal b s s x ∧ Sat b s x := by
 have h : Fits (2*s) (node t) := fun _ a => by have := centerCap pos p a;omega
 have sub (i) (hi : i<b+1) : Fits (2*s) (t i) := fun _ a => h _ (.down hi a)
 let x (i : Nat) := if z : i<b+1 then choose (forward _ (sub i z)) else 0
 have spec : MatchPeaks b t x := by
   intro i hi; simp only [x,dif_pos hi]; exact (choose_spec (forward _ (sub i hi))).1
 obtain ⟨j,hj,l⟩ := least x b
 have c := component (f:=x) hj
 have g := glue (K:=0) spec hj l (s:=1+total x (b+1)-x j) (by omega)
 have := uniquePeak p g.1
 refine ⟨x,spec,⟨?_,fun i hi => by have := l i hi; omega⟩,j,hj,by omega⟩
 intro i hi
 let z := fun k => if k=i then x k else 0
 have gap : ∃ k,k<b+1 ∧ z k=0 := by
   by_cases u : i=0
   · exact ⟨1,by omega,by simp [z,u]⟩
   exact ⟨0,by omega,by simp [z,Ne.symm u]⟩
 have a : Take (node t) (1+total z (b+1)) := by
   refine .join _ ?_ gap
   intro k hk; dsimp [z];split
   · exact (spec k hk).1
   exact .skip _
 have f := component (f:=z) hi
 rw [show z i=x i by simp [z]] at f
 have := p.2 _ a;omega
def Wins (n H K : Nat) (A x : Nat → Nat) :=
 Tight n H K x ∧ ∀ y, Tight n H K y → value n A y ≤ value n A x
theorem satOfTight {x} (h : Tight n H K x) : Sat n K x := by
 obtain ⟨_,j,_,a,_,_,e,_⟩ := h
 exact ⟨j,a,e⟩
theorem branchUpper (o : Opt b A) {x} (l : Legal b s s x) (w : Sat b s x) :
 value b A x ≤ A s := by
 obtain ⟨t,p,i⟩ := populate o b x
 rw [←(costBound o p).2.mpr i]
 exact (o s).2 _ (asPeak p l w)
theorem branchMax (pos : 0<b) (o : Opt b A) {t : Nat → Host b}
 (p : Peak (node t) s) (e : size (node t)=A s) :
 ∃ x, MatchPeaks b t x ∧ Ideal b A t x ∧ Wins b s s A x ∧ value b A x=A s := by
 obtain ⟨x,h,l,w⟩ := unpack pos p
 have g := branchUpper o l w
 have c := costBound o h
 change Cost b t=A s at e
 have eq := Nat.le_antisymm g (e ▸ c.1 : A s≤value b A x)
 have best : ∀ y, Legal b s s y → Sat b s y → value b A y ≤ value b A x :=
   fun y a u => by rw [eq];exact branchUpper o a u
 exact ⟨x,h,c.2.mp (e.trans eq.symm),⟨duplicate (increase pos o) pos l w best,
   fun y a => best y a.1 (satOfTight a)⟩,eq⟩
theorem branchHit (pos : 0<b) (o : Opt b A) (hs : 0<s) :
 ∃ x, Tight b s s x ∧ value b A x=A s := by
 obtain ⟨t,p,e⟩ := (o s).1
 cases t with
 | nil => have := uniquePeak p emptyPeak;omega
 | node t =>
   obtain ⟨x,_,_,a,g⟩ := branchMax pos o p e
   exact ⟨x,a.1,g⟩
theorem reconstruct (pos : 0<b) (o : Opt b A) {t : Nat → Host b} {x}
 (hs : 0<s) (h : MatchPeaks b t x) (i : Ideal b A t x) (w : Wins b s s A x) :
 Peak (node t) s ∧ size (node t)=A s := by
 obtain ⟨y,v,e⟩ := branchHit pos o hs
 refine ⟨asPeak h w.1.1 (satOfTight w.1),?_⟩
 change Cost b t=A s
 rw [(costBound o h).2.mpr i]
 exact Nat.le_antisymm (branchUpper o w.1.1 (satOfTight w.1)) (e ▸ w.2 y v)
end Extremal
