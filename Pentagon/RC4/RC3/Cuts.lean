import CutSearch
namespace Cut
open Chain Pinning
def sum (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => sum f n + f n
theorem one (f : Nat → Nat) (i n : Nat) (hi : i<n) : f i ≤ sum f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum]
    by_cases h : i=n
    · subst i; omega
    · have := ih (by omega); omega
theorem two (f : Nat → Nat) (i j n : Nat) (hi : i<n) (hj : j<n) (ne : i ≠ j) :
    f i + f j ≤ sum f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum]
    by_cases h : i=n
    · subst i; have := one f j n (by omega); omega
    by_cases g : j=n
    · subst j; have := one f i n (by omega); omega
    have := ih (by omega) (by omega); omega

theorem mono (f g : Nat → Nat) (n : Nat) (h : ∀ i, i<n → f i ≤ g i) :
    sum f n ≤ sum g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [sum]; exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))
theorem upper (f : Nat → Nat) (n : Nat)
    (h : ∀ i, i<n → f i ≤ 1)
    (pair : ∀ i j, i<n → j<n → i≠j → f i = 0 ∨ f j = 0) : sum f n ≤ 1 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum]
    by_cases hn : f n = 0
    · have := ih (fun i hi => h i (by omega)) (fun i j a b => pair i j (by omega) (by omega))
      omega
    have z : ∀ m, m ≤ n → sum f m = 0 := by
      intro m; induction m with
      | zero => simp [sum]
      | succ m im =>
        intro hm; rw [sum,im (by omega),(pair m n (by omega) (by omega) (by omega)).resolve_right hn]
    rw [z n (by omega)]; have := h n (by omega); omega

theorem zeroOff {s : Side} {a : Bool} {n : Nat} (h : off s a n = 0) :
    ∀ j, j<n → s j=a := by
  have aux : ∀ xs : List Nat, total (fun i => diff (s i) a) xs = 0 → ∀ i ∈ xs, s i=a := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih =>
      intro z i hi
      rw [total] at z
      rcases List.mem_cons.mp hi with eq|mem
      · subst i; unfold diff at z; split at z <;> first | assumption | omega
      · exact ih (by omega) i mem
  exact fun j hj => aux _ h j (List.mem_range.mpr hj)

def mid (b i : Nat) : Bool := decide (i≠0 ∧ i+1<b)
abbrev Shore := Nat → Side
def inside (b : Nat) (s : Shore) (i : Nat) := count (s i) (links (mid b i))
def start (i : Nat) := if i=0 then 0 else 6
def seam (s : Shore) (i : Nat) :=
  sum (fun j => diff (s i (start i+j)) (s (i+1) (perm j))) 6
def capacity (b : Nat) (s : Shore) := sum (inside b s) b + sum (seam s) (b-1)
def deviations (b : Nat) (s : Shore) (a : Bool) (i : Nat) :=
  off (s i) a (size (mid b i))

theorem triangle (x y a d : Bool) :
    diff a d ≤ diff x a + diff y d + diff x y := by
  cases x <;> cases y <;> cases a <;> cases d <;> decide

theorem portBudget (b : Nat) (s : Shore) (i : Nat) (h : i+1<b) (a d : Bool) :
    6*diff a d ≤ off (s i) a (ports (mid b i)) +
    off (s (i+1)) d (ports (mid b (i+1))) + seam s i := by
  have tr := fun j => triangle (s i (start i+j)) (s (i+1) (perm j)) a d
  have t0 := tr 0
  have t1 := tr 1
  have t2 := tr 2
  have t3 := tr 3
  have t4 := tr 4
  have t5 := tr 5
  have form (x : Side) (c : Bool) (m : Bool) :
      off x c (ports m) = sum (fun j => diff (x j) c) 6 +
        (if m then sum (fun j => diff (x (6+j)) c) 6 else 0) := by
    cases m <;> simp [off,ports,List.range_succ,total,List.append,sum] <;> omega
  rw [form,form]
  unfold seam
  by_cases z : i=0 <;> cases  mid b (i+1) <;>
    simp [mid,h,start,z,perm,sum] at t0 t1 t2 t3 t4 t5 ⊢ <;> omega

theorem seamZero {s : Shore} {i : Nat} (h : seam s i = 0) (j : Nat) (hj : j<6) :
    s i (start i+j) = s (i+1) (perm j) := by
  unfold seam at h
  have q := one (fun j => diff (s i (start i+j)) (s (i+1) (perm j))) j 6 hj
  rw [h] at q
  simpa [diff] using q

theorem allPorts (s : Side) (a : Bool) (m : Bool)
    (h : ∀ j, j < ports m → s j = a) : off s a (ports m) = 0 := by
  have aux : ∀ xs : List Nat, (∀ i ∈ xs, i<ports m) →
      total (fun i => diff (s i) a) xs = 0 := by
    intro xs; induction xs with
    | nil => simp [total]
    | cons i xs ih =>
      intro hi
      rw [total,h i (hi i (by simp)),ih (fun j hj => hi j (by simp [hj]))]
      simp [diff]
  exact aux _ (fun i hi => List.mem_range.mp hi)

theorem onto6 (j : Nat) (hj : j<6) : ∃ k, k<6 ∧ perm k=j := by
  have eq : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases eq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,by decide⟩
  · exact ⟨3,by decide⟩
  · exact ⟨1,by decide⟩
  · exact ⟨4,by decide⟩
  · exact ⟨2,by decide⟩
  · exact ⟨5,by decide⟩

theorem smallCut (b : Nat) (hb : b ≥ 2) (s : Shore) (low : capacity b s ≤ 4) :
    ∃ a, sum (deviations b s a) b ≤ 1 := by
  unfold capacity at low
  have inner (i : Nat) (hi : i<b) := one (inside b s) i b hi
  have outer (i : Nat) (hi : i+1<b) := one (seam s) i (b-1) (by omega)
  have chooseSide (i : Nat) : ∃ a, i<b →
      deviations b s a i ≤ 2 ∧ off (s i) a (ports (mid b i)) ≤ 2 ∧
      (deviations b s a i > 0 → inside b s i ≥ 3) ∧
      (deviations b s a i > 1 → inside b s i ≥ 4 ∧ off (s i) a (ports (mid b i)) = 2) := by
    by_cases h : i<b
    · have t : inside b s i ≤ 4 := by have := inner i h; omega
      obtain ⟨a,ha⟩ := block _ _ t
      exact ⟨a,fun _ => ha⟩
    · exact ⟨false,fun v => False.elim (h v)⟩
  let side := fun i => Classical.choose (chooseSide i)
  have spec := fun i => Classical.choose_spec (chooseSide i)
  have same (i : Nat) (hi : i+1<b) : side i = side (i+1) := by
    have t := portBudget b s i hi (side i) (side (i+1))
    have p := (spec i (by omega)).2.1
    have q := (spec (i+1) hi).2.1
    have pi := (spec i (by omega)).2.2.1
    have pj := (spec (i+1) hi).2.2.1
    have x := inner i (by omega)
    have y := inner (i+1) hi
    have z := outer i hi
    change off (s i) (side i) _ ≤ 2 at p
    change off (s (i+1)) (side (i+1)) _ ≤ 2 at q
    by_cases n : side i = side (i+1)
    · exact n
    rw [diff,if_neg n] at t
    have zi : off (s i) (side i) (size (mid b i)) = 0 := by
      change deviations b s (Classical.choose (chooseSide i)) i = 0
      omega
    have zj : off (s (i+1)) (side (i+1)) (size (mid b (i+1))) = 0 := by
      change deviations b s (Classical.choose (chooseSide (i+1))) (i+1) = 0
      omega
    rw [allPorts _ _ _ (fun j hj => zeroOff zi j (by
      have : ports (mid b i) ≤ size (mid b i) := by cases mid b i <;> decide
      omega)),allPorts _ _ _ (fun j hj => zeroOff zj j (by
      have : ports (mid b (i+1)) ≤ size (mid b (i+1)) := by cases mid b (i+1) <;> decide
      omega))] at t
    omega
  have agreed (i : Nat) (hi : i<b) : side i = side 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (same i hi).symm.trans (ih (by omega))
  let a := side 0
  have charge (i : Nat) (hi : i<b) :
      (deviations b s a i > 0 → inside b s i ≥ 3) ∧
      (deviations b s a i > 1 → inside b s i ≥ 4 ∧ off (s i) a (ports (mid b i)) = 2) := by
    dsimp only [a]
    rw [← agreed i hi]
    exact (spec i hi).2.2
  refine ⟨a,upper _ _ ?_ ?_⟩
  · intro i hi
    by_cases h : deviations b s a i > 1
    · obtain ⟨k,w⟩ := (charge i hi).2 h
      have t := inner i hi
      have clear (j : Nat) (hj : j<b) (ne : i≠j) (v : Nat) (hv : v<6) : s j v=a := by
        have p := two (inside b s) i j b hi hj ne
        have q := (charge j hj).1
        have r : deviations b s a j = 0 := by omega
        exact zeroOff r v (by unfold size; split <;> omega)
      have match0 (j : Nat) (hj : j+1<b) : seam s j = 0 := by
        have := outer j hj; omega
      have all : ∀ j, j < ports (mid b i) → s i j=a := by
        intro j hj
        by_cases h0 : i=0
        · subst i
          have jj : j<6 := by simpa [mid,ports] using hj
          simpa [start] using ( (seamZero (match0 0 (by omega)) j jj).trans
            (clear 1 (by omega) (by omega) _ (permRange jj)))
        by_cases jl : j<6
        · obtain ⟨u,hu,eu⟩ := onto6 j jl
          have hz := seamZero (match0 (i-1) (by omega)) u hu
          rw [show i-1+1=i by omega,eu] at hz
          rw [← hz]
          have pr := two (inside b s) i (i-1) b hi (by omega) (by omega)
          have cr := (charge (i-1) (by omega)).1
          have zr : deviations b s a (i-1)=0 := by omega
          exact zeroOff zr _ (by unfold start size; split <;> split <;> omega)
        · have mr : mid b i = true := by unfold ports at hj; split at hj <;> first | assumption | omega
          have next : i+1 < b := by simpa [mid,h0] using mr
          rw [mr] at hj
          change j<12 at hj
          have e := seamZero (match0 i next) (j-6) (by omega)
          rw [show start i+(j-6)=j by simp [start,h0];omega] at e
          exact e.trans (clear _ next (by omega) _ (permRange (by omega)))
      rw [allPorts _ _ _ all] at w
      omega
    · omega
  · intro i j hi hj ne
    have t := two (inside b s) i j b hi hj ne
    have u := (charge i hi).1
    have v := (charge j hj).1
    omega
#print axioms smallCut
end Cut
