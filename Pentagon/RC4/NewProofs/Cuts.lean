import Wide
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
-- Specialization of the Pentagon RC3 pruning proof to the single end block.
namespace Pinning
def total (f : α → Nat) : List α → Nat
 | [] => 0
 | x::xs => f x + total f xs
end Pinning
namespace Cut
abbrev Side := Nat → Bool
abbrev Edge := Nat × Nat
def links (_ : Bool) := Wide.edges
def size (_ : Bool) := 24
def ports (_ : Bool) := 6
def order (_ : Bool) := List.range 24
def Internal (m : Bool) (u v : Nat) :=
  (u,v) ∈ links m ∨ (v,u) ∈ links m
instance (m : Bool) (u v : Nat) : Decidable (Internal m u v) := by unfold Internal; infer_instance
def diff (x y : Bool) : Nat := if x=y then 0 else 1
def count (s : Side) (es : List Edge) := Pinning.total (fun e => diff (s e.1) (s e.2)) es
def fixed (todo : List Nat) (es : List Edge) :=
  es.filter fun e => !(todo.contains e.1 || todo.contains e.2)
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

end Cut
namespace Sharp
open Cut
def exceptional (m : Bool) (s : Side) (a : Bool) :=
  (List.range (size m)).filter (fun j => s j != a)
def shape (m : Bool) : List Nat → Bool
  | [] | [_] => true
  | [u,v] => decide (u<ports m ∧ v<ports m ∧ Internal m u v)
  | _ => false
def test (m : Bool) (s : Side) (a : Bool) := shape m (exceptional m s a)
def explore (mid : Bool) (s : Side) : List Nat → Bool
  | [] => decide (count s (links mid) > 4) || test mid s true || test mid s false
  | i::is => decide (count s (fixed (i::is) (links mid)) > 4) ||
    (explore mid (fun j => if j=i then true else s j) is &&
     explore mid (fun j => if j=i then false else s j) is)

theorem checked : [true,false].all (fun m =>
    (links m).all (fun e => e.1 < size m && e.2 < size m) &&
    (List.range (size m)).all (fun i => (order m).contains i) &&
    explore m (fun _ => false) (order m)) = true := by native_decide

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
    have te (a : Bool) : test m s a = test m t a := by
      have eq (xs : List Nat) (hx : ∀ j ∈ xs, j<size m) :
          xs.filter (fun j => s j != a) = xs.filter (fun j => t j != a) := by
        induction xs with
        | nil => rfl
        | cons j xs ih =>
          simp only [List.filter_cons,all j (hx j (by simp)),ih (fun k hk => hx k (by simp [hk]))]
      unfold test exceptional
      rw [eq _ (fun _ h => List.mem_range.mp h)]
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
    ∃ a, (exceptional m s a).length ≤ 1 ∨
    ∃ u v, exceptional m s a=[u,v] ∧ u<ports m ∧ v<ports m ∧ Internal m u v := by
  have c := List.all_eq_true.mp checked m (by cases m <;> simp)
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at c
  obtain ⟨a,ha⟩ := sound m (fun _ => false) s (order m) c.1.1 (by
    intro j hj hn
    have jn := c.1.2 j (List.mem_range.mpr hj)
    exact False.elim (hn (by simpa [List.contains_iff_exists_mem_beq] using jn))) c.2 h
  refine ⟨a,?_⟩
  unfold test at ha
  generalize exceptional m s a = xs at ha ⊢
  match xs with
  | [] => exact Or.inl (by decide)
  | [_] => exact Or.inl (by simp)
  | [u,v] => exact Or.inr ⟨u,v,rfl,of_decide_eq_true ha⟩
  | _::_::_::_ => simp only [shape, Bool.false_eq_true] at ha
#print axioms block
end Sharp
