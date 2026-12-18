import ExactGrid
import EndRank
namespace Transport
set_option maxHeartbeats 3000000
inductive Walk {α : Type} (R : α → α → Prop) (w : α → α → Int) : α → α → Nat → Int → Prop where
| stay (x) : Walk R w x x 0 0
| step {x y z n v} (h : R x y) (p : Walk R w y z n v) : Walk R w x z (n+1) (w x y+v)
theorem telescopes {α : Type} {R : α → α → Prop} {w : α → α → Int}
    (p : α → Int) (h : ∀ x y, R x y → (w x y - (p y - p x)) % 3 = 0)
    {x y n a} (k : Walk R w x y n a) : (a-(p y-p x))%3=0 := by
  induction k with
  | stay => simp
  | step e _ ih => have := h _ _ e; omega
inductive Kind | interior | straight | corner
open Kind Grid
def links : Kind → Nat → Nat → Prop
| interior,i,j => (i,j) ∈ [(0,3),(0,1),(1,4),(1,2),(2,5)]
| straight,i,j => (i,j) ∈ [(0,1),(1,2),(1,3),(2,4),(4,5)]
| corner,i,j => (i,j) ∈ [(0,1),(0,3),(1,2),(2,4),(3,5)]
theorem constant (k : Kind) (r : Nat → Int) (h : ∀ i j, links k i j → (r i-r j)%3=0)
    (i : Nat) (hi : i<6) : (r i-r 0)%3=0 := by
  have cases6 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  have u := h 0 1 (by cases k <;> unfold links <;> decide)
  cases k with
  | interior =>
    have := h 0 3 (by unfold links; decide)
    have := h 1 4 (by unfold links; decide)
    have := h 1 2 (by unfold links; decide)
    have := h 2 5 (by unfold links; decide)
    rcases cases6 with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  | straight =>
    have := h 1 2 (by unfold links; decide)
    have := h 1 3 (by unfold links; decide)
    have := h 2 4 (by unfold links; decide)
    have := h 4 5 (by unfold links; decide)
    rcases cases6 with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  | corner =>
    have := h 0 3 (by unfold links; decide)
    have := h 1 2 (by unfold links; decide)
    have := h 2 4 (by unfold links; decide)
    have := h 3 5 (by unfold links; decide)
    rcases cases6 with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
def coreEdge (t : Nat) (x y : V) := live t x ∧ live t y ∧ edge x y
structure Socket where
  kind : Kind
  site : Nat → V
  port : Nat → Nat
def closedJoins (t : Nat) (d : Socket) (w : W) (u : Rank.Weight) (j : Nat → Int) :=
  ∀ a b, links d.kind a b → ∃ n m x y, n+m=3 ∧
    Walk (Rank.Internal false) u (d.port a) (d.port b) n x ∧
    Walk (coreEdge t) w (d.site b) (d.site a) m y ∧ (j a+x-j b+y)%3=0
theorem glue (t : Nat) (d : Socket) (w : W) (u : Rank.Weight) (j : Nat → Int)
    (p : V → Int) (g : ∀ x y, coreEdge t x y → fits w p x y)
    (a : Rank.Anti u) (b : Rank.Closed false u) (c : closedJoins t d w u j) :
    ∃ q : Rank.Potential, (∀ i k, Rank.Internal false i k → Rank.Fits u q i k) ∧
        ∀ i, i<6 → (j i-(q (d.port i)-p (d.site i)))%3=0 := by
  obtain ⟨q,h⟩ := Rank.integrate_false u a b
  have f (i k : Nat) (e : Rank.Internal false i k) : Rank.Fits u q i k :=
    e.elim (Rank.useEdges h i k) (fun z => Rank.backward a (Rank.useEdges h k i z))
  let r := fun i => j i-q (d.port i)+p (d.site i)
  have z : ∀ i k, links d.kind i k → (r i-r k)%3=0 := by
    intro i k e
    obtain ⟨n,m,x,y,_,left,right,cl⟩ := c i k e
    have := telescopes q f left
    have := telescopes p g right
    dsimp only [r]; omega
  refine ⟨fun i => q i+r 0,?_,?_⟩
  · intro i k e
    have := f i k e
    unfold Rank.Fits at *
    dsimp; omega
  · intro i hi
    have h0 := constant _ r z i hi
    dsimp only [r] at h0 ⊢
    omega
theorem integrate {I : Type} (t : Nat) (d : I → Socket) (w : W) (u : I → Rank.Weight)
    (j : I → Nat → Int) (a : Grid.Anti w)
    (h : ∀ k i r, i<3*t+2 → r<6*t → (k=i ∨ k=i+1) → flat w k i r)
    (ha : ∀ i, Rank.Anti (u i)) (hb : ∀ i, Rank.Closed false (u i))
    (hc : ∀ i, closedJoins t (d i) w (u i) (j i)) :
    ∃ (p : V → Int) (q : I → Rank.Potential),
      (∀ x y, coreEdge t x y → fits w p x y) ∧
      (∀ i x y, Rank.Internal false x y → Rank.Fits (u i) (q i) x y) ∧
      ∀ i k, k<6 → (j i k-(q i ((d i).port k)-p ((d i).site k)))%3=0 := by
  have g (x y) (e : coreEdge t x y) := exactGrid t w a h x y e.1 e.2.1 e.2.2
  have r (i) := glue t (d i) w (u i) (j i) _ g (ha i) (hb i) (hc i)
  exact ⟨_,fun i => Classical.choose (r i),g,fun i => (Classical.choose_spec (r i)).1,
    fun i => (Classical.choose_spec (r i)).2⟩
#print axioms integrate
end Transport
