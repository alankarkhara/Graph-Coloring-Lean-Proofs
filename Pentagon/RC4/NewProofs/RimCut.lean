import Axes
namespace Grid.Cut
open Node V
set_option maxHeartbeats 3000000
def fivePorts : List Nat := [0,1,2,4,5]
theorem portFacts {a d : Nat} (u : a ∈ fivePorts) (w : d ∈ fivePorts) :
    a<6 ∧ off a≤5 ∧ doubled a≤4 ∧
    (off a=off d → a=d) ∧ (doubled a=doubled d → a=d) := by
  have k : fivePorts.all (fun x => fivePorts.all (fun y => decide
    (x<6 ∧ off x≤5 ∧ doubled x≤4 ∧ (off x=off y → x=y) ∧ (doubled x=doubled y → x=y))))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp k _ u) _ w)
def line (t k a : Nat) :=
  let z := side t k
  if z≤t then
    let i := if z=0 then doubled a else 6*z-1+off a
    2*(if 2*t+1≤k then 6*t+4-i else i)+2
  else
    let r := 6*(z-(t+1))+off a
    2*(if 2*t+1≤k then 6*t-r else r)+1
theorem injectLine {t k : Nat} (hk : k<4*t+2) : injOn (line t k) fivePorts := by
  intro a u d w eq
  obtain ⟨_,f,g,_p,_q⟩ := portFacts u w
  obtain ⟨_,j,l,_⟩ := portFacts w u
  have z : side t k ≤ 2*t := by unfold side; split <;> omega
  simp only [line] at eq
  split at eq <;> (repeat' split at eq) <;> omega
variable {t : Nat} {b : Node → Bool} {c : Edges} {v : Bool}
theorem rimLine (com : Common t b c v) {k a : Nat} (hk : k<4*t+2) (u : a ∈ fivePorts)
    (ne : b (base (rimEnd t k a))≠v) : line t k a ∈ c.map axis := by
  obtain ⟨_,f,g,_⟩ := portFacts u u
  have z : side t k ≤ 2*t := by unfold side; split <;> omega
  simp only [rimEnd,decide_eq_true_eq] at ne
  simp only [line]
  split
  · rename_i w
    rw [if_pos w] at ne
    exact com.cols _ _ (by split <;> omega) (by split <;> first | omega | (split <;> omega)) ne
  · rename_i w
    rw [if_neg w] at ne
    have eq (i r : Nat) : e i r=hor r (2*i) := by simp [hor]
    rw [eq] at ne
    exact com.rows _ _ (by split <;> omega) (by split <;> omega) ne
theorem rimSame (h : Covers t b c) (small : c.length≤4) (com : Common t b c v)
    (unif : Uniform t b) {i : Nat} (hi : i<bc t) (out : ¬i<ic t) :
    b (box i 0)=v := by
  apply Classical.byContradiction
  intro bad
  let k := i-ic t
  have hk : k<4*t+2 := by change i-ic t < 4*t+2; unfold bc at hi; omega
  let pay := fun e => if axis e=0 then line t k (ticket b v e) else axis e
  have sub : ∀ x ∈ fivePorts.map (line t k), x ∈ c.map pay := by
    intro x hx
    obtain ⟨a,u,rfl⟩ := List.mem_map.mp hx
    have ha := (portFacts u u).1
    by_cases w : b (base (site t i a))=v
    · obtain ⟨e,m,r,s⟩ := boxPay h hi ha (by rw [unif i hi a (by omega)]; exact bad) w
      exact List.mem_map.mpr ⟨e,m,by simp [pay,r,s]⟩
    rw [site,if_neg out] at w
    obtain ⟨e,m,r⟩ := List.mem_map.mp (rimLine com hk u w)
    have pos : line t k a ≠ 0 := by simp only [line]; split <;> omega
    exact List.mem_map.mpr ⟨e,m,by simp [pay,r,pos]⟩
  have q := subsetSize (ndImage _ _ (by decide : fivePorts.Nodup) (injectLine hk)) sub
  simp [fivePorts] at q; omega
#print axioms rimSame
end Grid.Cut
