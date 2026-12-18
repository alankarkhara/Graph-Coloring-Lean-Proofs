import Faces
namespace Grid
open V
set_option maxHeartbeats 2500000
abbrev W := V → V → Int
def Anti (w : W) := ∀ a b, w a b = - w b a
def fits (w : W) (p : V → Int) (a b : V) := (w a b - (p b - p a)) % 3 = 0
def flat (w : W) (j i r : Nat) :=
  (w (e j r) (o i r) + w (o i r) (s i r) + w (s i r) (o i (r+1)) +
    w (o i (r+1)) (e j (r+1)) + w (e j (r+1)) (e j r)) % 3 = 0
def bottom (w : W) : Nat → Int
| 0 => 0
| i+1 => bottom w i + w (e i 0) (o i 0) + w (o i 0) (e (i+1) 0)
def pe (w : W) (i : Nat) : Nat → Int
| 0 => bottom w i
| r+1 => pe w i r + w (e i r) (e i (r+1))
def po (w : W) (i : Nat) : Nat → Int
| 0 => bottom w i + w (e i 0) (o i 0)
| r+1 => po w i r + w (o i r) (s i r) + w (s i r) (o i (r+1))
def pot (w : W) : V → Int
| e i r => pe w i r
| o i r => po w i r
| s i r => po w i r + w (o i r) (s i r)
theorem exactGrid (t : Nat) (w : W) (a : Anti w)
    (h : ∀ j i r, i<3*t+2 → r<6*t → (j=i ∨ j=i+1) → flat w j i r) :
    ∀ u v, live t u → live t v → edge u v → fits w (pot w) u v := by
  have hor (j i r : Nat) (hi : i<3*t+2) (hr : r≤6*t) (eji : j=i ∨ j=i+1) :
      fits w (pot w) (e j r) (o i r) := by
    unfold fits
    simp only [pot]
    induction r with
    | zero =>
      rcases eji with rfl|rfl
      · rw [po,pe]; omega
      · rw [po,pe,bottom,a (o i 0) (e (i+1) 0)]; omega
    | succ r ih =>
      have k := h j i r hi (by omega) eji
      unfold flat at k
      rw [a (o i (r+1)) (e j (r+1)),a (e j (r+1)) (e j r)] at k
      have u := ih (by omega)
      rw [po,pe]; omega
  have rev (u v : V) (k : fits w (pot w) u v) : fits w (pot w) v u := by
    unfold fits at *
    rw [a v u]; omega
  have even (i r : Nat) : fits w (pot w) (e i r) (e i (r+1)) := by
    simp only [fits,pot,pe]; omega
  have down (i r : Nat) : fits w (pot w) (o i r) (s i r) := by
    simp only [fits,pot]; omega
  have up (i r : Nat) : fits w (pot w) (s i r) (o i (r+1)) := by
    simp only [fits,pot,po]; omega
  intro u v hu hv huv
  cases u <;> cases v <;> simp [live,edge] at hu hv huv
  · obtain ⟨rfl,k⟩ := huv
    rcases k with rfl|rfl
    · exact even _ _
    · exact rev _ _ (even _ _)
  · obtain ⟨k,rfl⟩ := huv
    exact hor _ _ _ hv.1 hv.2 k
  · obtain ⟨k,rfl⟩ := huv
    exact rev _ _ (hor _ _ _ hu.1 hu.2 k)
  · obtain ⟨rfl,k⟩ := huv
    rcases k with rfl|rfl
    · exact down _ _
    · exact rev _ _ (up _ _)
  · obtain ⟨rfl,k⟩ := huv
    rcases k with rfl|rfl
    · exact rev _ _ (down _ _)
    · exact up _ _
#print axioms exactGrid
end Grid
