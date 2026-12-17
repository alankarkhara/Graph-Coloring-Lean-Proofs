import Digital
namespace Digits
open Digital
-- Count the ones by repeatedly stripping the least significant bit.
def ones (n : Nat) : Nat :=
 if n = 0 then 0 else ones (n/2) + n%2
termination_by n
decreasing_by omega
def total : Nat → Int
 | 0 => 0
 | n+1 => total n + 2 ^ ones n
theorem increment (n : Nat) : f (n+1) - f n = 2 ^ ones n := by
 by_cases h : n = 0
 · subst n; rw [ones]; simp [z,one]
 have ih := increment (n/2)
 rw [ones, if_neg h]
 rcases parity n with ⟨u,rfl⟩|⟨u,rfl⟩
 · rw [show 2*u/2=u by omega] at *
   rw [odd,even,show 2*u%2=0 by omega]; simp only [Nat.add_zero]; omega
 · rw [show (2*u+1)/2=u by omega] at *
   rw [show 2*u+1+1=2*(u+1) by omega,even,odd,show (2*u+1)%2=1 by omega,Int.pow_succ]; omega
termination_by n
decreasing_by omega
theorem sumEq (n : Nat) : total n = f n := by
 induction n with
 | zero => exact z.symm
 | succ n ih => rw [total,ih,← increment]; omega
def last (k a : Nat) := total (2^k) - total (2^k-a)
theorem interval (a b k : Nat) (h : b ≤ a) :
 total a + 2*total b ≤ total (a+b) ∧
 (a+b ≤ 2^k → 2*last k (a+b) ≤ 2*last k a + last k b) := by
 simp only [last,sumEq]
 exact ⟨binary a b h, Digital.reverse k a b h⟩
#print axioms interval
-- Produce an attaining table, rather than assuming that an optimizer exists.
def A (i : Nat) := (f (i+1)-1)/2
theorem pos (i : Nat) : i > 0 → ones i > 0 := by
  intro h
  rw [ones, if_neg (by omega)]
  by_cases t : i/2 = 0
  · omega
  have := pos (i/2) (by omega)
  omega
termination_by i
decreasing_by omega
theorem oddSum (i : Nat) : 2*A i+1=f (i+1) := by
 induction i with
 | zero => simp [A,one]
 | succ n ih =>
   have step := increment (n+1)
   have nz := pos (n+1) (by omega)
   obtain ⟨k,hk⟩ : ∃ k, ones (n+1) = k+1 := ⟨ones (n+1)-1, by omega⟩
   rw [hk,Int.pow_succ] at step
   unfold A at *;omega
theorem table : RootOpt A := by
 constructor
 · simp [A,one]
 · intro i j ij
   have ineq := binary (j+1) (i+1) (by omega)
   rw [show j+1+(i+1)=i+j+1+1 by omega] at ineq
   have := oddSum (i+j+1)
   have := oddSum i
   have := oddSum j
   omega
 intro s hs
 let i := (s-1)/2
 let j := s-1-i
 have h : i ≤ j ∧ j ≤ i+1 ∧ i+j+1=s := by dsimp [i,j]; omega
 refine ⟨i,j,h.1,h.2.2,?_⟩
 have v := merge (i+1) (j+1) (by omega) (by omega)
 rw [show i+1+(j+1)=s+1 by omega] at v
 have := oddSum i
 have := oddSum j
 have := oddSum s
 omega
theorem splitValue (K k : Nat) (pos : 1 ≤ K)
 (lo : 3*2^k ≤ 2*(K+2)) (hi : K+2 ≤ 3*2^k) :
 (∀ i j l, splitOK K i j l → 2*size A i j l+2 ≤ total (2^k)+total (K+2-2^k)) ∧
 (∃ i j l, splitOK K i j l ∧ 2*size A i j l+2 = total (2^k)+total (K+2-2^k)) := by
 simp only [sumEq]
 exact exactFour A table K k pos lo hi
#print axioms sumEq
#print axioms table
#print axioms splitValue
end Digits
