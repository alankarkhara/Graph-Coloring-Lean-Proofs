import Girth7
import Bridge
namespace Grid
open V Node
set_option maxHeartbeats 2500000
structure Geometry (t : Nat) : Prop where
  complete : ∀ v, v ∈ vertices t ↔ liveN t v
  nodup : (vertices t).Nodup
  order : (vertices t).length=198*(t*t)+240*t+53
  simple : ∀ x, liveN t x → ¬WN t x x
  symmetric : ∀ x y, WN t x y → WN t y x
  regular : ∀ x, liveN t x → degree4 t x
  connected : ∀ x, liveN t x → Reach t x
  no3 : ∀ x y z, liveN t x → liveN t y → liveN t z →
    WN t x y → WN t y z → WN t z x → [x,y,z].Nodup → False
  no4 : ∀ x y z w, liveN t x → liveN t y → liveN t z → liveN t w →
    WN t x y → WN t y z → WN t z w → WN t w x → [x,y,z,w].Nodup → False
  has5 : ∃ q : Pentagon (layout t), ∀ v ∈ trace (layout t) q, liveN t v
theorem geometry (t : Nat) (ht : 0<t) : Geometry t := by
  obtain ⟨s,_,k⟩ := existsState t
  have h : 0<bc t := by unfold bc; omega
  refine ⟨enumerates t,once t,(order t).trans (arithmetic t).2.1,
    fun x hx e => k.2 x x hx hx e rfl,?_,regular t ht,connected t,fun _ _ _ => triangle,
    fun _ _ _ _ => square,firstRing t 0 h,by simp [trace,firstRing,liveN,h]⟩
  intro x y e
  cases x with
  | base u =>
    cases y with
    | base v => cases u <;> cases v <;> simp [WN,wire,edge] at * <;> omega
    | box => exact e
  | box =>
    cases y with
    | base => exact e
    | box => exact ⟨Eq.symm e.1,Or.symm e.2⟩
theorem family (t : Nat) (ht : 0<t) :
    Geometry t ∧ (∃ u, painted t u ∧ fixedSize t u) ∧
    (∀ (pins : List (Pentagon (layout t))) (s : State),
      painted t s → fixedSize t s → narrow t pins s →
      bc t ≤ pins.length ∧ (vertices t).length < 33*pins.length) ∧
    (∀ B : Bags t, ∃ i, ∃ f : Fin (6*t+1) → V, (∀ j, live t (f j) ∧ B.occ (f j) i) ∧
        ∀ j k, f j=f k → j=k) ∧
    (∀ (g : Red.Graph) (S : Red.L), Red.Encoding t g S →
      (Red.residual g S).1=[] ∧ Red.Verified g S [] (Red.residual g S).2 ∧
      ∃ c, Red.Proper g S c) := by
  refine ⟨geometry t ht,(linkedPinning t).1,?_,wide,fun _ _ => Red.labelFree⟩
  intro pins s a b h
  rw [order]
  exact pinBound pins s (iffColor.mpr ⟨a,b⟩) h
#print axioms family
end Grid
