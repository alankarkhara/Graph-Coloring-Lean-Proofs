import Faces
namespace Grid
set_option maxHeartbeats 2000000
-- A rooted tree is represented by its ancestor order and depth.
structure Tree where
  up : Nat → Nat → Prop
  depth : Nat → Nat
  refl : ∀ a, up a a
  trans : ∀ {a b c}, up a b → up b c → up a c
  chain : ∀ {a b c}, up a c → up b c → depth a ≤ depth b → up a b
def Region := Nat → Prop
def meet (P Q : Region) := ∃ i, P i ∧ Q i
structure Span (T : Tree) (P : Region) where
  top : Nat
  atTop : P top
  above : ∀ i, P i → T.up top i
  closed : ∀ i j, P i → T.up top j → T.up j i → P j
variable {T : Tree} {P Q : Region}
theorem Span.hit (p : Span T P) (q : Span T Q) (h : meet P Q)
    (d : T.depth p.top ≤ T.depth q.top) : P q.top ∧ T.up p.top q.top := by
  obtain ⟨i,hi,hj⟩ := h
  have u := T.chain (p.above i hi) (q.above i hj) d
  exact ⟨p.closed i _ hi u (q.above i hj),u⟩
theorem glue (p : Span T P) (q : Span T Q) (h : meet P Q) :
    Nonempty (Span T (fun i => P i ∨ Q i)) := by
  have aux {A B : Region} (a : Span T A) (b : Span T B) (m : meet A B)
      (le : T.depth a.top ≤ T.depth b.top) :
      ∀ i, B i → T.up a.top i ∧ ∀ j, T.up a.top j → T.up j i → A j ∨ B j := by
    obtain ⟨h1,h2⟩ := a.hit b m le
    intro i hi
    have bi := b.above i hi
    refine ⟨T.trans h2 bi,?_⟩
    intro j aj ji
    by_cases e : T.depth j ≤ T.depth b.top
    · exact Or.inl (a.closed _ _ h1 aj (T.chain ji bi e))
    · exact Or.inr (b.closed _ _ hi (T.chain bi ji (by omega)) ji)
  by_cases d : T.depth p.top ≤ T.depth q.top
  · have k := aux p q h d
    exact ⟨⟨p.top,Or.inl p.atTop,fun i w => w.elim (p.above i) (fun e => (k i e).1),
      fun i j w a b => w.elim (fun e => Or.inl (p.closed i j e a b)) (fun e => (k i e).2 j a b)⟩⟩
  · have k := aux q p (by obtain ⟨i,l,r⟩ := h; exact ⟨i,r,l⟩) (by omega)
    exact ⟨⟨q.top,Or.inr q.atTop,fun i w => w.elim (fun e => (k i e).1) (q.above i),
      fun i j w a b => w.elim (fun e => ((k i e).2 j a b).symm) (fun e => Or.inr (q.closed i j e a b))⟩⟩
open V
def col : V → Nat | e i _ => 2*i | o i _ | s i _ => 2*i+1
def row : V → Nat | e _ r | o _ r | s _ r => r
structure Bags (t : Nat) where
  tree : Tree
  occ : V → Region
  part : ∀ v, live t v → Span tree (occ v)
  covers : ∀ a b, live t a → live t b → edge a b → meet (occ a) (occ b)
variable {t : Nat} (B : Bags t)
structure Strip (B : Bags t) (coord : V → Nat) (k : Nat) (f : Nat → V) (n : Nat) where
  set : Region
  span : Span B.tree set
  sound : ∀ i, set i → ∃ v, live t v ∧ B.occ v i ∧ coord v=k
  incl : ∀ j, j≤n → ∀ i, B.occ (f j) i → set i
theorem makeStrip (coord : V → Nat) (k : Nat) (f : Nat → V) (n : Nat)
    (ok : ∀ j, j≤n → live t (f j) ∧ coord (f j)=k)
    (link : ∀ j, j<n → edge (f j) (f (j+1))) : Nonempty (Strip B coord k f n) := by
  induction n with
  | zero =>
    obtain ⟨h,g⟩ := ok 0 (by omega)
    exact ⟨⟨B.occ (f 0),B.part _ h,fun i hi => ⟨_,h,hi,g⟩,
       fun j hj => by rw [show j=0 by omega]; exact fun _ v => v⟩⟩
  | succ n ih =>
    obtain ⟨a⟩ := ih (fun j h => ok j (by omega)) (fun j h => link j (by omega))
    obtain ⟨h,g⟩ := ok (n+1) (by omega)
    obtain ⟨i,l,r⟩ := B.covers _ _ (ok n (by omega)).1 h (link n (by omega))
    obtain ⟨u⟩ := glue a.span (B.part _ h) ⟨i,a.incl n (by omega) i l,r⟩
    refine ⟨⟨_,u,fun j m => m.elim (a.sound j) (fun e => ⟨_,h,e,g⟩),?_⟩⟩
    intro j hj z hz
    by_cases d : j=n+1
    · exact Or.inr (d ▸ hz)
    · exact Or.inl (a.incl j (by omega) z hz)
def hor (r j : Nat) := if j%2=0 then e (j/2) r else o (j/2) r
def ver (x j : Nat) := if x%2=0 then e (x/2) j else if j%2=0 then o (x/2) (j/2) else s (x/2) (j/2)
def len (t x : Nat) := if x%2=0 then 6*t else 12*t
theorem horizontal (r : Nat) (hr : r≤6*t) : Nonempty (Strip B row r (hor r) (6*t+4)) := by
  apply makeStrip
  · intro j hj; unfold hor; split <;> simp [row,live] <;> omega
  · intro j _hj; unfold hor; split <;> split <;> simp [edge] <;> omega
theorem verticalLine (x : Nat) (hx : x≤6*t) : Nonempty (Strip B col x (ver x) (len t x)) := by
  apply makeStrip
  · intro j hj; unfold len at hj; unfold ver
    split
    · simp [col,live]; split at hj <;> omega
    split <;> simp [col,live] <;> split at hj <;> omega
  · intro j _hj; unfold ver
    split
    · simp [edge]
    split <;> split <;> simp [edge] <;> omega
theorem deepest (n : Nat) (d : Fin (n+1) → Nat) :
    ∃ i, ∀ j, d j ≤ d i := by
  have h (k : Nat) (hk : k≤n) : ∃ i, ∀ j : Fin (n+1), j.val≤k → d j ≤ d i := by
    induction k with
    | zero =>
      refine ⟨⟨0,by omega⟩,?_⟩
      intro j hj
      rw [show j = (⟨0,by omega⟩ : Fin (n+1)) from Fin.ext (by simp; omega)]; exact Nat.le_refl _
    | succ k ih =>
      obtain ⟨i,h⟩ := ih (by omega)
      let z : Fin (n+1) := ⟨k+1,by omega⟩
      by_cases le : d z ≤ d i
      · refine ⟨i,?_⟩
        intro j hj
        by_cases e : j.val≤k
        · exact h _ e
        · rw [show j=z from Fin.ext (by dsimp [z]; omega)]; exact le
      · refine ⟨z,?_⟩
        intro j hj
        by_cases e : j.val≤k
        · exact Nat.le_trans (h _ e) (by omega)
        · rw [show j=z from Fin.ext (by dsimp [z]; omega)]; exact Nat.le_refl _
  obtain ⟨i,k⟩ := h n (by omega)
  exact ⟨i,fun j => k j (by omega)⟩
theorem wide :
    ∃ i, ∃ f : Fin (6*t+1) → V, (∀ j, live t (f j) ∧ B.occ (f j) i) ∧
        ∀ j k, f j=f k → j=k := by
  let H := fun j : Fin (6*t+1) => Classical.choice (horizontal B j.val (by omega))
  let W := fun j : Fin (6*t+1) => Classical.choice (verticalLine B j.val (by omega))
  have pair (r x : Fin (6*t+1)) : meet (H r).set (W x).set := by
    let j := if x.val%2=0 then r.val else 2*r.val
    have eq : ver x.val j = hor r.val x.val := by
      dsimp [ver,j,hor]
      split <;> simp
    have hz : j ≤ len t x.val := by dsimp [j,len]; split <;> omega
    have hx : live t (hor r.val x.val) := by unfold hor; split <;> simp [live] <;> omega
    let b := B.part _ hx
    refine ⟨b.top,(H r).incl x.val (by omega) _ b.atTop,(W x).incl j hz _ ?_⟩
    rw [eq]; exact b.atTop
  obtain ⟨r,hr⟩ := deepest (6*t) (fun j => B.tree.depth (H j).span.top)
  obtain ⟨x,hx⟩ := deepest (6*t) (fun j => B.tree.depth (W j).span.top)
  have collect (i : Nat) (coord : V → Nat)
      (h : ∀ j : Fin (6*t+1), ∃ v, live t v ∧ B.occ v i ∧ coord v=j.val) :
      ∃ f : Fin (6*t+1) → V, (∀ j, live t (f j) ∧ B.occ (f j) i) ∧ ∀ j k, f j=f k → j=k := by
    let f := fun j => Classical.choose (h j)
    have a (j) : live t (f j) ∧ B.occ (f j) i ∧ coord (f j)=j.val := Classical.choose_spec (h j)
    refine ⟨f,fun j => ⟨(a j).1,(a j).2.1⟩,?_⟩
    intro j k e
    exact Fin.ext ((a j).2.2.symm.trans ((congrArg coord e).trans (a k).2.2))
  by_cases d : B.tree.depth (H r).span.top ≤ B.tree.depth (W x).span.top
  · exact ⟨_,collect (W x).span.top row (fun j => (H j).sound _
      ((H j).span.hit (W x).span (pair j x) (Nat.le_trans (hr j) d)).1)⟩
  · refine ⟨_,collect (H r).span.top col ?_⟩
    intro j
    obtain ⟨i,u,v⟩ := pair r j
    exact (W j).sound _ ((W j).span.hit (H r).span ⟨i,v,u⟩
      (Nat.le_trans (hx j) (Nat.le_of_not_ge d))).1
#print axioms wide
end Grid
