import Channels
import Boundary7
namespace Grid
open V Node
set_option maxHeartbeats 3500000
def nbr (t : Nat) (v x : Node) := liveN t x ∧ wire (layout t) v x
def degree4 (t : Nat) (v : Node) := ∃ l : List Node, l.Nodup ∧ l.length=4 ∧
    ∀ x, x ∈ l ↔ nbr t v x
theorem baseEq (t : Nat) (v : V) (x : Node) :
    nbr t (base v) x ↔ (∃ w, x=base w ∧ live t w ∧ edge v w) ∨ Hook t v x := by
  cases x with
  | base w => simp [nbr,liveN,wire,Hook]
  | box i j =>
    simp [nbr,liveN,wire,joinAt,layout,Hook]
    constructor
    · rintro ⟨_,a,b,c⟩; exact ⟨i,a,j,b,c,rfl,rfl⟩
    · rintro ⟨k,a,l,b,c,rfl,rfl⟩; exact ⟨⟨a,by omega⟩,a,b,c⟩
theorem subDegree (t i r : Nat) (hi : i<3*t+2) (hr : r<6*t) : degree4 t (base (s i r)) := by
  refine ⟨[base (o i r),base (o i (r+1)),inner t i r 0,inner t i r 1],?_,rfl,?_⟩
  · simp [inner]
  intro x
  rw [baseEq,subHooks hi hr]
  have eq : (∃ w, x=base w ∧ live t w ∧ edge (s i r) w) ↔
      x=base (o i r) ∨ x=base (o i (r+1)) := by
    constructor
    · rintro ⟨w,rfl,_,k⟩
      cases w <;> simp [edge] at * <;> omega
    · rintro (rfl|rfl)
      · exact ⟨_,rfl,⟨hi,by omega⟩,rfl,.inl rfl⟩
      · exact ⟨_,rfl,⟨hi,hr⟩,rfl,.inr rfl⟩
  simp [eq,or_assoc]
def horizontalN (t i r : Nat) (x : Node) (below above : Node) :=
  (i>0 ∧ x=base (hor r (i-1))) ∨ (i<6*t+4 ∧ x=base (hor r (i+1))) ∨
  (r>0 ∧ x=below) ∨ (r<6*t ∧ x=above)
def dn (i r : Nat) := base (if i%2=0 then e (i/2) (r-1) else s (i/2) (r-1))
def up (i r : Nat) := base (if i%2=0 then e (i/2) (r+1) else s (i/2) r)
theorem originalEdges (t i r : Nat) (hi : i≤6*t+4) (hr : r≤6*t) (x : Node) :
    (∃ w, x=base w ∧ live t w ∧ edge (hor r i) w) ↔
      horizontalN t i r x (dn i r) (up i r) := by
  cases x with
  | box => simp [horizontalN,dn,up]
  | base w =>
    simp only [Node.base.injEq,exists_eq_left']
    cases w <;> unfold horizontalN hor dn up <;>
      (repeat' split) <;> simp [hor,live,edge] <;> omega
end Grid
