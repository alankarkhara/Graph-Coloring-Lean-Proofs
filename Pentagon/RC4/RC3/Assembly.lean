import Triangular
namespace Basis
open Linear Chain Cut Layout Rank
def spike (i j : Nat) : Form := fun x y =>
  (if x=L i j ∧ y.1=i+1 then 1 else 0) - (if y=L i j ∧ x.1=i+1 then 1 else 0)
theorem spikeAnti (i j : Nat) : anti (spike i j) := by
  intro x y; unfold spike; omega
theorem onTail (b i j : Nat) : zero (rows (seams i ++ blocks b b)) (spike i j) := by
  intro f hf
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
  rcases List.mem_append.mp hq with h|h
  · obtain ⟨k,hk,ht⟩ := (inSeams i q).mp h
    simp [joins5] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl <;>
      simp [circ,spike,L,R,show k≠i by omega,show k+1≠i+1 by omega,show k≠i+1 by omega]
  · obtain ⟨k,_,ht⟩ := (inBlocks b b q).mp h
    obtain ⟨⟨a,c,d,e,f⟩,_,rfl⟩ := List.mem_map.mp ht
    by_cases hk : k=i <;> simp [circ,spike,L,lift5,inside,hk]
theorem seamInd (b n : Nat) : independent (rows (seams n ++ blocks b b)) := by
  induction n with
  | zero => exact blockInd b b
  | succ i ih =>
    rw [seams,List.append_assoc]
    refine ⟨⟨spike i 5,spikeAnti _ _,?_,?_⟩,⟨spike i 4,spikeAnti _ _,?_,?_⟩,
      ⟨spike i 3,spikeAnti _ _,?_,?_⟩,⟨spike i 2,spikeAnti _ _,?_,?_⟩,
      ⟨spike i 1,spikeAnti _ _,?_,onTail b i 1⟩,ih⟩
    all_goals first | (simp [circ,L,R,spike]; done) | skip
    · intro f hf
      simp [List.map_append] at hf
      rcases hf with rfl|rfl|rfl|rfl|hf
      all_goals first | apply onTail b i 5 f; simpa [rows] using hf | simp [circ,L,R,spike]
    · intro f hf
      simp [List.map_append] at hf
      rcases hf with rfl|rfl|rfl|hf
      all_goals first | apply onTail b i 4 f; simpa [rows] using hf | simp [circ,L,R,spike]
    · intro f hf
      simp [List.map_append] at hf
      rcases hf with rfl|rfl|hf
      all_goals first | apply onTail b i 3 f; simpa [rows] using hf | simp [circ,L,R,spike]
    · intro f hf
      simp [List.map_append] at hf
      rcases hf with rfl|hf
      all_goals first | apply onTail b i 2 f; simpa [rows] using hf | simp [circ,L,R,spike]
theorem basisSize (b : Nat) (hb : 2≤b) : (rows (basis b)).length = 30*b-11 := by
  have len (n : Nat) : (seams n).length = 5*n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [seams,List.length_append,ih]; simp [joins5]; omega
  have pref (n : Nat) (hn : n+1<b) : (blocks b (n+1)).length=22+25*n := by
    induction n with
    | zero => simp [blocks,units,mid,localList]
    | succ n ih =>
      rw [blocks,List.length_append,ih (by omega)]
      simp [units,mid,hn,localList]
      omega
  have h := pref (b-2) (by omega)
  rw [show b-2+1=b-1 by omega] at h
  have he : blocks b b=units b (b-1) ++ blocks b (b-1) := by
    cases b with
    | zero => omega
    | succ n => rfl
  simp only [rows,basis,List.length_map,List.length_append,len,he,h]
  simp [units,mid,show b-1+1=b by omega,localList]
  omega
end Basis
