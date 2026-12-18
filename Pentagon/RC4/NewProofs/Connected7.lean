import Order7
namespace Grid
open Node V
set_option maxHeartbeats 2000000
inductive Reach (t : Nat) : Node → Prop where
| root : Reach t (base (e 0 0))
| step {x y} (a : Reach t x) (h : liveN t y) (z : wire (layout t) x y) : Reach t y
theorem row0 (t r : Nat) (h : r≤6*t) : Reach t (base (e 0 r)) := by
  induction r with
  | zero => exact .root
  | succ r ih => exact .step (ih (by omega)) ⟨by omega,h⟩ ⟨rfl,Or.inl rfl⟩
theorem baseRow (t i r : Nat) (hi : i≤3*t+2) (hr : r≤6*t) :
    Reach t (base (e i r)) := by
  induction i with
  | zero => exact row0 _ _ hr
  | succ i ih =>
    have a : Reach t (base (o i r)) := .step (ih (by omega)) ⟨hi,hr⟩ ⟨Or.inl rfl,rfl⟩
    exact .step a ⟨hi,hr⟩ ⟨Or.inr rfl,rfl⟩
theorem connectedCore (t : Nat) (v : V) (hv : live t v) : Reach t (base v) := by
  cases v with
  | e i r => exact baseRow _ _ _ hv.1 hv.2
  | o i r => exact .step (baseRow t i r (Nat.le_of_lt hv.1) hv.2) hv ⟨Or.inl rfl,rfl⟩
  | s i r =>
    have a : Reach t (base (o i r)) :=
      .step (baseRow t i r (Nat.le_of_lt hv.1) (Nat.le_of_lt hv.2)) ⟨hv.1,Nat.le_of_lt hv.2⟩ ⟨Or.inl rfl,rfl⟩
    exact .step a hv ⟨rfl,Or.inl rfl⟩
theorem connected (t : Nat) (x : Node) (h : liveN t x) : Reach t x := by
  cases x with
  | base v => exact connectedCore t v h
  | box i j =>
    obtain ⟨hi,hj⟩ := h
    have r0 : Reach t (box i 0) :=
      .step (connectedCore t _ (realSite t i 0 hi (by decide))) ⟨hi,by decide⟩ ⟨hi,by decide,rfl⟩
    have r1 : Reach t (box i 1) := .step r0 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r6 : Reach t (box i 6) := .step r0 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r10 : Reach t (box i 10) := .step r0 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r2 : Reach t (box i 2) := .step r1 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r11 : Reach t (box i 11) := .step r1 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r9 : Reach t (box i 9) := .step r6 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r16 : Reach t (box i 16) := .step r6 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r19 : Reach t (box i 19) := .step r6 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r13 : Reach t (box i 13) := .step r10 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r14 : Reach t (box i 14) := .step r10 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r18 : Reach t (box i 18) := .step r10 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r3 : Reach t (box i 3) := .step r2 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r8 : Reach t (box i 8) := .step r2 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r15 : Reach t (box i 15) := .step r11 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r22 : Reach t (box i 22) := .step r11 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r20 : Reach t (box i 20) := .step r9 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r12 : Reach t (box i 12) := .step r16 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r7 : Reach t (box i 7) := .step r19 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r17 : Reach t (box i 17) := .step r19 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r21 : Reach t (box i 21) := .step r13 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r23 : Reach t (box i 23) := .step r14 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r4 : Reach t (box i 4) := .step r3 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have r5 : Reach t (box i 5) := .step r21 ⟨hi,by decide⟩ ⟨rfl,by decide⟩
    have c : j=0 ∨ j=1 ∨ j=6 ∨ j=10 ∨ j=2 ∨ j=11 ∨ j=9 ∨ j=16 ∨ j=19 ∨ j=13 ∨ j=14 ∨ j=18 ∨ j=3 ∨ j=8 ∨ j=15 ∨ j=22 ∨ j=20 ∨ j=12 ∨ j=7 ∨ j=17 ∨ j=21 ∨ j=23 ∨ j=4 ∨ j=5 := by omega
    rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
#print axioms connected
end Grid
