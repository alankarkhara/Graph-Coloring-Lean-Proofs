import Short
import Width7
namespace Grid
open V
set_option maxHeartbeats 2500000
def ic (t : Nat) := (3*t+2)*(2*t)
def bc (t : Nat) := ic t+(4*t+2)
def count (t : Nat) := (6*t+5)*(6*t+1)+(3*t+2)*(6*t)+24*bc t
theorem arithmetic (t : Nat) :
    bc t=6*(t*t)+8*t+2 ∧ count t=198*(t*t)+240*t+53 ∧
    33*bc t=count t+24*t+13 ∧ (6*t+4)*(6*t)+27*bc t=count t+1 := by
  unfold count bc ic
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have quad (a : Nat) : t*(t*a)=a*(t*t) := by rw [← Nat.mul_assoc,Nat.mul_comm]
  simp only [quad, Nat.mul_assoc 2 3 24] 
  omega
def side (t k : Nat) := if k < 2*t+1 then k else k-(2*t+1)
def off (j : Nat) := [0,3,1,4,2,5][j]!
def doubled (j : Nat) := [0,2,4,0,3,1][j]!
-- Boundary order starts twice at lower left and again at upper right.
def rimEnd (t k a : Nat) : V :=
  let z := side t k
  let rev := decide (2*t+1≤k)
  if z≤t then
    let i := if z=0 then doubled a else 6*z-1+off a
    hor (if rev then 6*t else 0) (if rev then 6*t+4-i else i)
  else
    let r := 6*(z-(t+1))+off a
    e (if rev then 0 else 3*t+2) (if rev then 6*t-r else r)
def site (t i a : Nat) :=
  if i<ic t then s (i/(2*t)) (3*(i%(2*t))+a%3) else rimEnd t (i-ic t) a
def group (t i : Nat) : Zone :=
  if i<ic t then .strip (i/(2*t)) (i%(2*t)) else .rim
theorem situs (t i a : Nat) (_ha : a<6) : zone t (group t i) (site t i a) := by
  unfold group site
  split
  · simp [zone]; omega
  · dsimp [rimEnd]
    split
    · unfold hor
      repeat' first | split | simp [zone] | omega
    · simp only [zone]
      split <;> simp
def layout (t : Nat) : Layout t (bc t) :=
  ⟨group t,site t,fun i _ a ha => situs t i a ha⟩
theorem placed (t i : Nat) : listed (layout t) i := by
  unfold listed
  simp only [layout,group,site]
  split
  · left
    refine ⟨_,_,rfl,fun a _ => ⟨_,rfl,by omega,by omega⟩⟩
  right
  refine ⟨rfl,?_⟩
  dsimp only [rimEnd]
  by_cases k : side t (i-ic t) ≤ t
  · left
    refine ⟨if decide (2*t+1≤i-ic t) then 6*t else 0,by split <;> simp,?_⟩
    intro a _
    rw [if_pos k]
    unfold hor
    repeat' first | exact ⟨_,Or.inl rfl⟩ | exact ⟨_,Or.inr rfl⟩ | split
  · right
    refine ⟨if decide (2*t+1≤i-ic t) then 0 else 3*t+2,by split <;> simp,?_⟩
    intro a _
    rw [if_neg k]
    exact ⟨_,rfl⟩
theorem realSite (t i a : Nat) (hi : i<bc t) (ha : a<6) : live t (site t i a) := by
  unfold site
  split
  · rename_i h
    have kt : 0<2*t := by
      by_cases z : t=0
      · simp [ic,z] at h
      · omega
    have x := (Nat.div_lt_iff_lt_mul kt).mpr (show i<(3*t+2)*(2*t) from h)
    have r := Nat.mod_lt i kt
    simp only [live]; omega
  · rename_i h
    have bound : side t (i-ic t) ≤ 2*t := by unfold bc at hi; unfold side; split <;> omega
    have k : off a ≤ 5 ∧ doubled a ≤ 4 := by
      have z : (List.range 6).all (fun j => decide (off j≤5 ∧ doubled j≤4)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp z a (List.mem_range.mpr ha))
    dsimp only [rimEnd]
    split
    · have ph (x y : Nat) (hx : x≤6*t+4) (hy : y≤6*t) : live t (hor y x) := by unfold hor; split <;> simp [live] <;> omega
      apply ph <;> repeat' first | split | omega
    · simp only [live]; split <;> omega
end Grid
