import BlockRank
namespace Rank
open Cut Chain
set_option maxHeartbeats 3000000
def pathOK (w : Weight) (p : Potential) (s : Nat) :=
  ∀ j, j < 5 → Fits w p (s+j) (s+(j+1))
theorem pathFits {m : Bool} {w : Weight} {p : Potential}
    (h : allEdges w p (links m)) (s : Nat) (hs : s=0 ∨ s=6 ∧ m=true) :
    pathOK w p s := by
  intro j hj
  apply useEdges h
  have hj' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  cases m <;> rcases hs with rfl|⟨rfl,hx⟩ <;> try contradiction
  all_goals skip <;> rcases hj' with rfl|rfl|rfl|rfl|rfl <;> decide
def seam (l r : Weight) (s : Nat) (v : Nat → Int) : Prop :=
  (v 0 + r 0 1 + r 1 2 - v 1 - l (s+0) (s+1)) % 3 = 0 ∧
  (v 1 + r 2 3 + r 3 4 - v 2 - l (s+1) (s+2)) % 3 = 0 ∧
  (v 1 - r 1 2 - v 3 - l (s+1) (s+2) - l (s+2) (s+3)) % 3 = 0 ∧
  (v 2 - r 3 4 - v 4 - l (s+2) (s+3) - l (s+3) (s+4)) % 3 = 0 ∧
  (v 4 + r 3 4 + r 4 5 - v 5 - l (s+4) (s+5)) % 3 = 0
def defect (p q : Potential) (s : Nat) (v : Nat → Int) (j : Nat) :=
  v j + p (s+j) - q (perm j)
theorem consistent {l r : Weight} {s : Nat} {v : Nat → Int} {p q : Potential}
    (hl : pathOK l p s) (hr : pathOK r q 0) (h : seam l r s v) :
    ∀ j, j < 6 → (defect p q s v j - defect p q s v 0) % 3 = 0 := by
  obtain ⟨a,b,c,d,e⟩ := h
  have l0 := hl 0 (by decide)
  have l1 := hl 1 (by decide)
  have l2 := hl 2 (by decide)
  have l3 := hl 3 (by decide)
  have l4 := hl 4 (by decide)
  have r0 := hr 0 (by decide)
  have r1 := hr 1 (by decide)
  have r2 := hr 2 (by decide)
  have r3 := hr 3 (by decide)
  have r4 := hr 4 (by decide)
  intro j hj
  have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  unfold Fits at *
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [defect,perm,Nat.reduceAdd] at * <;> omega
def shift (d : Nat → Int) : Nat → Int
 | 0 => 0
 | i+1 => shift d i + d i
theorem spanDual (b : Nat) (w : Nat → Weight) (v : Nat → Nat → Int)
    (hw : ∀ i, i<b → Anti (w i) ∧ Closed (mid b i) (w i))
    (hov : ∀ i, i+1<b → seam (w i) (w (i+1)) (start i) (v i)) :
    ∃ f : Nat → Potential,
      (∀ i, i<b → allEdges (w i) (f i) (links (mid b i))) ∧
      ∀ i, i+1<b → ∀ j, j<6 →
        (v i j - (f (i+1) (perm j) - f i (start i+j))) % 3 = 0 := by
  have ex (i : Nat) : ∃ p, i<b → allEdges (w i) p (links (mid b i)) := by
    by_cases hi : i<b
    · obtain ⟨ha,hc⟩ := hw i hi
      have hx : ∃ p, allEdges (w i) p (links (mid b i)) := by
        cases he : mid b i <;> rw [he] at hc
        · exact integrate_false _ ha hc
        · exact integrate_true _ ha hc
      exact ⟨hx.choose, fun _ => hx.choose_spec⟩
    · exact ⟨fun _ => 0,fun h => False.elim (hi h)⟩
  let p := fun i => (ex i).choose
  have hp (i : Nat) (hi : i<b) : allEdges (w i) (p i) (links (mid b i)) := (ex i).choose_spec hi
  let d := fun i => defect (p i) (p (i+1)) (start i) (v i) 0
  refine ⟨fun i j => p i j + shift d i, ?_, ?_⟩
  · intro i hi
    have h := hp i hi
    generalize links (mid b i) = es at h ⊢
    induction es with
    | nil => trivial
    | cons e es ih =>
      obtain ⟨a,b⟩ := e
      refine ⟨?_, ih h.2⟩
      have hh := h.1
      unfold Fits at *
      dsimp only
      omega
  · intro i hi j hj
    have hs : start i=0 ∨ start i=6 ∧ mid b i=true := by
      unfold start mid
      split <;> simp [*]
    have hh := consistent (pathFits (hp i (by omega)) _ hs)
      (pathFits (hp (i+1) hi) 0 (Or.inl rfl)) (hov i hi) j hj
    dsimp only
    rw [shift]
    simp only [d,defect] at hh ⊢
    omega
#print axioms spanDual
end Rank
