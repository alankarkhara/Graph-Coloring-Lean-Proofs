import Structure
import Geometry
namespace Cut
abbrev Side := Nat → Bool
abbrev Edge := Nat × Nat
def links (mid : Bool) := if mid then Structure.e1 else Structure.e0
def size (mid : Bool) := if mid then 30 else 24
def ports (mid : Bool) := if mid then 12 else 6
def order (mid : Bool) : List Nat :=
  if mid then [0,1,2,3,21,4,5,13,17,11,25,14,20,8,7,6,12,16,18,19,23,27,22,24,26,15,28,29,9,10]
  else [0,1,2,3,4,5,6,8,21,17,19,7,13,10,15,9,11,18,20,12,16,23,14,22]

def diff (x y : Bool) : Nat := if x=y then 0 else 1
def count (s : Side) (es : List Edge) := Pinning.total (fun e => diff (s e.1) (s e.2)) es
def fixed (todo : List Nat) (es : List Edge) :=
  es.filter fun e => !(todo.contains e.1 || todo.contains e.2)
def off (s : Side) (a : Bool) (n : Nat) := Pinning.total (fun i => diff (s i) a) (List.range n)
def test (mid : Bool) (s : Side) (a : Bool) : Bool :=
  let k := count s (links mid)
  let z := off s a (size mid)
  let p := off s a (ports mid)
  decide (z ≤ 2 ∧ p ≤ 2 ∧ (z > 0 → k ≥ 3) ∧ (z > 1 → k ≥ 4 ∧ p = 2))
def explore (mid : Bool) (s : Side) : List Nat → Bool
  | [] => decide (count s (links mid) > 4) || test mid s true || test mid s false
  | i::is => decide (count s (fixed (i::is) (links mid)) > 4) ||
    (explore mid (fun j => if j=i then true else s j) is &&
     explore mid (fun j => if j=i then false else s j) is)

theorem checked : [true,false].all (fun m =>
    (links m).all (fun e => e.1 < size m && e.2 < size m) &&
    (List.range (size m)).all (fun i => (order m).contains i) &&
    explore m (fun _ => false) (order m)) = true := by native_decide

theorem prune (s t : Side) (todo : List Nat) (es : List Edge) (n : Nat)
    (inRange : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (agree : ∀ j, j<n → j ∉ todo → s j=t j) :
    count s (fixed todo es) ≤ count t es := by
  induction es with
  | nil => simp [count,fixed,Pinning.total]
  | cons e es ih =>
    have h := inRange e (by simp)
    have ht := ih (fun x hx => inRange x (by simp [hx]))
    unfold count fixed at *
    simp only [List.filter_cons,Pinning.total]
    split
    · rename_i keep
      simp [List.contains_iff_exists_mem_beq] at keep
      simp only [Pinning.total,agree _ h.1 keep.1,agree _ h.2 keep.2]
      omega
    · omega

theorem sound (m : Bool) (s t : Side) (todo : List Nat)
    (inRange : ∀ e ∈ links m, e.1 < size m ∧ e.2 < size m)
    (agree : ∀ j, j<size m → j ∉ todo → s j=t j)
    (ok : explore m s todo = true) (low : count t (links m) ≤ 4) :
    ∃ a, test m t a = true := by
  induction todo generalizing s with
  | nil =>
    have all : ∀ j, j<size m → s j=t j := fun j hj => agree j hj (by simp)
    have cnt : count s (links m) = count t (links m) := by
      have a := prune s t [] _ _ inRange (fun j h _ => all j h)
      have b := prune t s [] _ _ inRange (fun j h _ => (all j h).symm)
      have eq : fixed [] (links m) = links m := by cases m <;> decide
      rw [eq] at a b
      omega
    have offs (a : Bool) (n : Nat) (hn : n ≤ size m) : off s a n = off t a n := by
      have aux (xs : List Nat) (hx : ∀ i ∈ xs, i<size m) :
          Pinning.total (fun i => diff (s i) a) xs = Pinning.total (fun i => diff (t i) a) xs := by
        induction xs with
        | nil => rfl
        | cons i xs ih =>
          simp only [Pinning.total,all i (hx i (by simp)),ih (fun j hj => hx j (by simp [hj]))]
      exact aux _ (fun i hi => Nat.lt_of_lt_of_le (List.mem_range.mp hi) hn)
    have te (a : Bool) : test m s a = test m t a := by
      unfold test
      rw [cnt,offs a (size m) (by omega),offs a (ports m) (by cases m <;> decide)]
    simp only [explore,Bool.or_eq_true,decide_eq_true_eq,cnt,te] at ok
    rcases ok with (bad|h)|h
    · omega
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  | cons i is ih =>
    have base := prune s t (i::is) _ _ inRange agree
    simp only [explore,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    have sub : explore m (fun j => if j=i then t i else s j) is = true := by
      cases  t i
      · exact (ok.resolve_left (by omega)).2
      · exact (ok.resolve_left (by omega)).1
    apply ih _ _ sub
    intro j hj hnot
    by_cases e : j=i
    · simp [e]
    · simp [e,agree j hj (by simp [e,hnot])]

theorem block (m : Bool) (s : Side) (h : count s (links m) ≤ 4) :
    ∃ a, off s a (size m) ≤ 2 ∧ off s a (ports m) ≤ 2 ∧
    (off s a (size m) > 0 → count s (links m) ≥ 3) ∧
    (off s a (size m) > 1 → count s (links m) ≥ 4 ∧ off s a (ports m) = 2) := by
  have c := List.all_eq_true.mp checked m (by cases m <;> simp)
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at c
  obtain ⟨a,ha⟩ := sound m (fun _ => false) s (order m) c.1.1 (by
    intro j hj hn
    have jn := c.1.2 j (List.mem_range.mpr hj)
    exact False.elim (hn (by simpa [List.contains_iff_exists_mem_beq] using jn))) c.2 h
  exact ⟨a,of_decide_eq_true ha⟩
end Cut
