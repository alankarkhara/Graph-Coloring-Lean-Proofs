import Girth
namespace Sharp
open Cut Rank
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
  | _::_::_::_ => contradiction
#print axioms block
end Sharp
