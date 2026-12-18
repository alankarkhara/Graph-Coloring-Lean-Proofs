import Wide
namespace Linked
open Wide
def near (i j : Nat) := edges.contains (i,j) || edges.contains (j,i)
def sep (i j : Nat) :=
  if i == j then 0 else if near i j then 1 else
  if (List.range 24).any (fun k => near i k && near k j) then 2 else 3
def gap (i j : Nat) := i-j+(j-i)
def valid (p x : List Nat) (ts : List (Nat × Nat)) :=
  (p.mergeSort (fun a b => a<=b) == List.range 6) &&
  (List.range 6).all (fun i => (List.range 6).all fun j =>
    i==j || decide (3 ≤ sep p[i]! p[j]! + gap x[i]! x[j]!)) &&
  ts.length == 5 &&
  ts.all (fun (i,j) => gap p[i]! p[j]! + gap x[i]! x[j]! == 3) &&
  (ts.foldl (fun S e =>
    if S.contains e.1 && !(S.contains e.2) then e.2 :: S else S) [0]).length == 6
theorem seams :
    valid [0,1,2,3,4,5] [0,2,4,0,2,4] [(0,3),(0,1),(1,4),(1,2),(2,5)] = true ∧
    valid [0,2,4,1,3,5] [0,1,2,3,4,5] [(0,1),(1,2),(1,3),(2,4),(4,5)] = true ∧
    valid [0,3,5,1,4,2] [0,0,1,2,3,4] [(0,1),(0,3),(1,2),(2,4),(3,5)] = true := by
  native_decide

def savings : List Nat → Nat
  | [] => 0
  | d::ds => (d-3)+savings ds
def total : List Nat → Nat
  | [] => 0
  | d::ds => d+total ds
theorem bound (ds : List Nat) (s : Nat) (hs : s≤4)
    (ht : total ds ≤ 2*s) (hm : ∀ d ∈ ds, d≤s+1) :
    savings ds ≤ s-2 := by
  have aux (xs : List Nat) (hx : total xs ≤ 3) : savings xs=0 := by
    induction xs with
    | nil => rfl
    | cons d xs ih => simp only [total] at hx; rw [savings,ih (by omega)];omega
  have four (xs : List Nat) (hx : total xs ≤ 4) : savings xs≤1 := by
    induction xs with
    | nil => simp [savings]
    | cons d xs ih =>
      simp only [total] at hx
      rw [savings]
      by_cases a : d=0
      · have := ih (by omega);omega
      · rw [aux xs (by omega)];omega
  induction ds with
  | nil => simp [savings]
  | cons d ds ih =>
    simp only [total] at ht
    have a := hm d (by simp)
    rw [savings]
    by_cases b : d≤3
    · have := ih (by omega) (fun x hx => hm x (by simp [hx]));omega
    · by_cases c : total ds≤3
      · rw [aux ds c];omega
      · have := four ds (by omega);omega

theorem cost (s e : Nat) (ds : List Nat) (hs : 2≤s) (hu : s≤4) (he : e<s)
    (ht : total ds ≤ 2*s) (hm : ∀ d ∈ ds, d≤6)
    (hc : e>0 → ∀ d ∈ ds, d≤s+1) :
    6 + 2*e + 2*savings ds ≤ 4*s := by
  by_cases h : e>0
  · have := bound ds s hu ht (hc h);omega
  · have half (xs : List Nat) (b : ∀ d ∈ xs, d≤6) :
        2*savings xs ≤ total xs := by
      induction xs with
      | nil => simp [savings,total]
      | cons d xs ih =>
        simp only [List.forall_mem_cons] at b
        rw [savings,total]
        have := ih b.2
        omega
    have sm (xs : List Nat) (a : total xs ≤ 4) :
        savings xs ≤ 1 := by
      have zero (ys : List Nat) (u : total ys≤3) : savings ys = 0 := by
        induction ys with
        | nil => rfl
        | cons d ys ih =>
          rw [total] at u
          rw [savings, ih (by omega)]; omega
      induction xs with
      | nil => simp [savings]
      | cons d xs ih =>
        rw [total] at a
        rw [savings]
        by_cases r : d=0
        · have := ih (by omega); omega
        · rw [zero xs (by omega)]; omega
    have := half ds hm
    by_cases l : s=2
    · have := sm ds (by omega); omega
    · omega
#print axioms cost
#print axioms seams
end Linked
