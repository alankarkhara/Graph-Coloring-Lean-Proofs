import Std
/- A row is one incidence count for a block. A pin contributes at most
   two incidences. The cost is the excess support at a designated pentagon. -/
namespace Pinning
def total (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + total f xs

theorem split (f g : α → Nat) (xs : List α) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [total, ih]; omega

theorem count (xs : List α) (f : α → Nat) (k : Nat)
    (h : ∀ x ∈ xs, f x ≤ k) : total f xs ≤ k * xs.length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [total, List.length_cons, Nat.mul_succ]
    omega

theorem transpose (xs : List α) (ys : List β) (f : α → β → Nat) :
    total (fun x => total (f x) ys) xs =
    total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    simp only [total]
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [total, Nat.zero_add]; exact ih
  | cons x xs ih =>
    simp only [total, ih]
    exact (split (f x) (fun y => total (fun a => f a y) xs) ys).symm

theorem cover (xs : List α) (touch cost : α → Nat)
    (h : ∀ x ∈ xs, touch x = 0 → 1 ≤ cost x) :
    xs.length ≤ total touch xs + total cost xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have step := h a (by simp)
    have rest := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, total]
    omega

theorem deficit (blocks : List α) (pins : List β) (hit : α → β → Nat)
    (support : α → Nat) (delta : Nat)
    (locality : ∀ p ∈ pins, total (fun x => hit x p) blocks ≤ 2)
    (flex : ∀ x ∈ blocks, total (hit x) pins = 0 → 3 ≤ support x)
    (dominates : total (fun x => support x - 2) blocks ≤ delta) :
    blocks.length - 2 * pins.length ≤ delta := by
  have h := cover blocks (fun x => total (hit x) pins)
    (fun x => support x - 2) (fun x hx hx0 => by
      have := flex x hx hx0
      change 1 ≤ support x - 2
      omega)
  rw [transpose blocks pins hit] at h
  have j := count pins (fun p => total (fun x => hit x p) blocks) 2 locality
  omega

theorem threshold (n b k : Nat) (size : n + 12 = 30 * b)
    (done : b - 2*k ≤ 0) : (n + 71) / 60 ≤ k := by omega
#print axioms deficit
#print axioms threshold
end Pinning
