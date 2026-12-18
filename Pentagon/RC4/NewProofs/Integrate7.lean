import Seams7
namespace Grid.Seams
open Node V
set_option maxHeartbeats 3500000
abbrev Weight := Node → Node → Int
def Skew (w : Weight) := ∀ x y, w x y = -w y x
def sum5 (w : Weight) (a b c d z : Node) := w a b+w b c+w c d+w d z+w z a
def Closed (t : Nat) (w : Weight) :=
  ∀ p : LiveRing t, sum5 w p.val.a p.val.c p.val.e p.val.f p.val.z % 3=0
variable {t : Nat} {w : Weight}
theorem close (h : Closed t w) {a b c d z : Node}
    (A : liveN t a) (B : liveN t b) (C : liveN t c) (D : liveN t d) (E : liveN t z)
    (q : loop5 (layout t) a b c d z) : sum5 w a b c d z % 3=0 := by
  have l : ∀ x ∈ [a,b,c,d,z], liveN t x := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption
  exact h ⟨⟨a,b,c,d,z,q,fun i j m => (show i<bc t ∧ j<24 from l (box i j) m).1⟩,l⟩
def coreW (w : Weight) (x y : V) := w (base x) (base y)
def blockW (w : Weight) (i a d : Nat) := w (box i a) (box i d)
theorem coreExact (sk : Skew w) (h : Closed t w) :
    ∀ x y, live t x → live t y → edge x y → fits (coreW w) (pot (coreW w)) x y := by
  apply exactGrid t _ (fun a b => sk _ _)
  intro j i r hi hr eq
  have hj : j≤3*t+2 := by omega
  exact close h (a:=base (.e j r)) (b:=base (.o i r)) (c:=base (.s i r))
    (d:=base (.o i (r+1))) (z:=base (.e j (r+1)))
    ⟨hj,by omega⟩ ⟨hi,by omega⟩ ⟨hi,hr⟩ ⟨hi,hr⟩ ⟨hj,hr⟩
    (by simp [loop5,wire,edge]; omega)
theorem internalLive {a d : Nat} (p : Rank.Internal false a d) : a<24 ∧ d<24 := by
  rcases p with k|k
  · exact of_decide_eq_true (List.all_eq_true.mp Grid.bounds _ k)
  exact And.symm (of_decide_eq_true (List.all_eq_true.mp Grid.bounds _ k))
theorem boxExact (sk : Skew w) (h : Closed t w) (i : Nat) (hi : i<bc t) :
    ∃ q, ∀ a d, Rank.Internal false a d → Rank.Fits (blockW w i) q a d := by
  have a : Rank.Anti (blockW w i) := fun _ _ => sk _ _
  have b : Rank.Closed false (blockW w i) := by
    intro x y z m n xy yz zm mn nx nd
    exact close h (a:=box i x) (b:=box i y) (c:=box i z) (d:=box i m) (z:=box i n)
      ⟨hi,(internalLive xy).1⟩ ⟨hi,(internalLive yz).1⟩ ⟨hi,(internalLive zm).1⟩
      ⟨hi,(internalLive mn).1⟩ ⟨hi,(internalLive nx).1⟩
      ⟨⟨rfl,xy⟩,⟨rfl,yz⟩,⟨rfl,zm⟩,⟨rfl,mn⟩,⟨rfl,nx⟩,by simpa using nd⟩
  obtain ⟨q,k⟩ := Rank.integrate_false _ a b
  exact ⟨q,fun x y e => e.elim (Rank.useEdges k x y) (fun p => Rank.backward a (Rank.useEdges k y x p))⟩
theorem next {a : Nat} (ha : a<5) : Rank.Internal false a (a+1) := by
  have k : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases k with rfl|rfl|rfl|rfl|rfl <;> unfold Rank.Internal <;> decide
def residual (t : Nat) (w : Weight) (i : Nat) (q : Nat → Int) (a : Nat) :=
  w (base (site t i a)) (box i a) - q a + pot (coreW w) (site t i a)
theorem coherent (sk : Skew w) (h : Closed t w) (i : Nat) (hi : i<bc t)
    (q : Nat → Int) (f : ∀ a d, Rank.Internal false a d → Rank.Fits (blockW w i) q a d) :
    Coherent t i (residual t w i q) := by
  intro a d hd bridge
  have ha : a<6 := by unfold Bridge at bridge; rcases bridge with x|x|x <;> omega
  have A := realSite t i a hi ha
  have D := realSite t i d hi hd
  have B : liveN t (box i a) := ⟨hi,by omega⟩
  have C : liveN t (box i d) := ⟨hi,by omega⟩
  have J : WN t (base (site t i a)) (box i a) := ⟨hi,ha,rfl⟩
  have K : WN t (box i d) (base (site t i d)) := ⟨hi,hd,rfl⟩
  have Z := sk (box i d) (base (site t i d))
  have ad : a<5 := by rcases bridge with x|x|x <;> omega
  have U := f _ _ (next ad)
  unfold residual
  rcases bridge with ⟨e,m,l,x,y⟩|⟨e,x⟩|⟨e,x⟩
  · have ne : site t i a ≠ site t i d := by
      intro bad
      subst d
      by_cases inner : i<ic t
      · simp [site,inner] at bad; omega
      have k : i-ic t<4*t+2 := by unfold bc at hi; omega
      have z := rimApart t (i-ic t) a (a+1) k ha hd (by omega)
      simp [site,inner] at bad
      exact (z.1 bad).1 (next ad)
    have p := coreExact sk h _ _ D l (edgeRev y)
    have r := coreExact sk h _ _ l A (edgeRev x)
    have n1 : site t i a ≠ m := by intro u; rw [← u] at x; cases g : site t i a <;> rw [g] at x <;> simp [edge] at x
    have n2 : site t i d ≠ m := by intro u; rw [← u] at y; cases g : site t i d <;> rw [g] at y <;> simp [edge] at y
    have T := close h (a:=base (site t i a)) (z:=base m) (d:=base (site t i d)) A B C D l
      ⟨J,⟨rfl,by rw [e]; exact next ad⟩,K,edgeRev y,edgeRev x,by simp [ne,n1,n2]; omega⟩
    subst d
    simp only [show a+1+1=a+2 by rfl,show a+2+1=a+3 by rfl,sum5,Rank.Fits,blockW,fits,coreW] at T U p r ⊢
    omega
  · have p := coreExact sk h _ _ D A (edgeRev x)
    have n1 : site t i a ≠ site t i d := by intro u; rw [u] at x; cases g : site t i d <;> rw [g] at x <;> simp [edge] at x
    have V := f _ _ (next (a:=a+1) (by omega))
    have T := close h (a:=base (site t i a)) (c:=box i (a+1)) (z:=base (site t i d)) A B ⟨hi,by omega⟩ C D
      ⟨J,⟨rfl,next ad⟩,⟨rfl,by rw [e]; exact next (by omega)⟩,K,edgeRev x,by simp [n1]; omega⟩
    subst d
    simp only [show a+1+1=a+2 by rfl,show a+2+1=a+3 by rfl,sum5,Rank.Fits,blockW,fits,coreW] at T U V p ⊢
    omega
  · have V := f _ _ (next (a:=a+1) (by omega))
    have W := f _ _ (next (a:=a+2) (by omega))
    rw [← x] at K Z ⊢
    have T := close h (a:=base (site t i a)) (c:=box i (a+1)) (d:=box i (a+2)) A B ⟨hi,by omega⟩ ⟨hi,by omega⟩ C
      ⟨J,⟨rfl,next ad⟩,⟨rfl,next (by omega)⟩,⟨rfl,by rw [e]; exact next (by omega)⟩,K,by simp; omega⟩
    subst d
    simp only [show a+1+1=a+2 by rfl,show a+2+1=a+3 by rfl,sum5,Rank.Fits,blockW] at T U V W
    omega
def Exact (t : Nat) (w : Weight) := ∃ p : Node → Int,
  ∀ x y, liveN t x → liveN t y → WN t x y → (w x y-(p y-p x))%3=0
theorem integrateAll (sk : Skew w) (h : Closed t w) : Exact t w := by
  have blocks (i : Nat) : ∃ q : Nat → Int, i<bc t →
      (∀ a d, Rank.Internal false a d → Rank.Fits (blockW w i) q a d) ∧
      ∀ a, a<6 → (w (base (site t i a)) (box i a)-(q a-pot (coreW w) (site t i a)))%3=0 := by
    by_cases hi : i<bc t
    · obtain ⟨q,k⟩ := boxExact sk h i hi
      let r := residual t w i q
      have f := coherent sk h i hi q k
      refine ⟨fun j => q j+r 0,fun _ => ⟨?_,?_⟩⟩
      · intro a d e
        have z := k a d e
        unfold Rank.Fits at z ⊢
        dsimp only; omega
      intro a ha
      have u : (r a-r 0)%3=0 := by
        by_cases inner : i<ic t
        · exact interior inner r f a ha
        exact outer hi inner r f a ha
      change (residual t w i q a-r 0)%3=0 at u
      unfold residual at u
      dsimp only; omega
    exact ⟨fun _ => 0,fun e => (hi e).elim⟩
  let q := fun i => Classical.choose (blocks i)
  let p : Node → Int := fun x => match x with
    | base v => pot (coreW w) v
    | box i a => q i a
  refine ⟨p,?_⟩
  intro x y hx hy e
  cases x with
  | base x =>
    cases y with
    | base y => exact coreExact sk h _ _ hx hy e
    | box i a =>
      have k : site t i a=x := e.2.2
      subst x
      exact ((Classical.choose_spec (blocks i)) e.1).2 a e.2.1
  | box i a =>
    cases y with
    | box j d =>
      have k : i=j := e.1
      subst j
      exact ((Classical.choose_spec (blocks i)) hx.1).1 _ _ e.2
    | base y =>
      have k : site t i a=y := e.2.2
      subst y
      have z := ((Classical.choose_spec (blocks i)) e.1).2 a e.2.1
      change (w (base (site t i a)) (box i a)-(p (box i a)-p (base (site t i a))))%3=0 at z
      rw [sk]; omega
theorem exactClosed (h : Exact t w) : Closed t w := by
  obtain ⟨p,k⟩ := h
  rintro ⟨⟨a,b,c,d,e,⟨u,v,x,y,z,_⟩,_⟩,l⟩
  simp only [trace] at l
  have A := l a (by simp)
  have B := l b (by simp)
  have C := l c (by simp)
  have D := l d (by simp)
  have E := l e (by simp)
  have := k a b A B u
  have := k b c B C v
  have := k c d C D x
  have := k d e D E y
  have := k e a E A z
  simp only [sum5]; omega
theorem annihilator (sk : Skew w) : Closed t w ↔ Exact t w :=
  ⟨integrateAll sk,exactClosed⟩
#print axioms annihilator
end Grid.Seams
