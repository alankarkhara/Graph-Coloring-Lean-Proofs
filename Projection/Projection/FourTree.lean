import Center
import Digits
namespace Extremal
set_option maxHeartbeats 2000000
variable {A : Nat → Nat} {K M : Nat}
theorem trio (i j : Nat) (e : i≤j) :
 Tight 2 (i+j+1) (i+j+1) (fun n => if n=2 then j else i) := by
 refine ⟨⟨?_,?_⟩,0,1,by decide,by decide,by decide,?_,rfl⟩
 · intro k _;dsimp only;split <;> omega
 · intro k _;simp [total];split <;> omega
 simp [total];omega
theorem quartet (i j l : Nat) (e : Digital.splitOK K i j l) :
 Tight 3 (K/2) K (fun n => if n=2 then j else if n=3 then l else i) := by
 unfold Digital.splitOK at e
 refine ⟨⟨?_,?_⟩,0,1,by decide,by decide,by decide,?_,rfl⟩
 · intro k _;dsimp only; (repeat' split) <;> omega
 · intro k _;simp [total]; (repeat' split) <;> omega
 simp [total];omega
theorem threeSlots (A : Nat → Nat) {x} (t : Tight 2 K K x) :
 ∃ i j, i≤j ∧ i+j+1=K ∧ value 2 A x=1+2*A i+A j := by
 obtain ⟨⟨_,h⟩,r,s,hr,hs,ne,e,f⟩ := t
 have h0 := h 0 (by decide)
 have h1 := h 1 (by decide)
 have h2 := h 2 (by decide)
 simp [total,value] at e h0 h1 h2 ⊢
 have pair : (x 0=x r ∧ x 1=x r) ∨ (x 0=x r ∧ x 2=x r) ∨ (x 1=x r ∧ x 2=x r) := by
   have ar : r=0 ∨ r=1 ∨ r=2 := by omega
   have asz : s=0 ∨ s=1 ∨ s=2 := by omega
   rcases ar with rfl|rfl|rfl <;> rcases asz with rfl|rfl|rfl <;> omega
 rcases pair with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
 · rw [a,b]
   exact ⟨x r,x 2,by omega,by omega,by omega⟩
 · rw [a,b]
   exact ⟨x r,x 1,by omega,by omega,by omega⟩
 · rw [a,b]
   exact ⟨x r,x 0,by omega,by omega,by omega⟩
theorem fourSlots (A : Nat → Nat) {x} (t : Tight 3 (K/2) K x) :
 ∃ i j l, Digital.splitOK K i j l ∧ value 3 A x=1+2*A i+A j+A l := by
 obtain ⟨⟨cap,h⟩,r,s,hr,hs,ne,e,f⟩ := t
 have h0 := h 0 (by decide)
 have c0 := cap 0 (by decide)
 have h1 := h 1 (by decide)
 have c1 := cap 1 (by decide)
 have h2 := h 2 (by decide)
 have c2 := cap 2 (by decide)
 have h3 := h 3 (by decide)
 have c3 := cap 3 (by decide)
 simp [total,value] at e h0 h1 h2 h3 ⊢
 have pair : (x 0=x r ∧ x 1=x r) ∨ (x 0=x r ∧ x 2=x r) ∨ (x 0=x r ∧ x 3=x r) ∨ (x 1=x r ∧ x 2=x r) ∨ (x 1=x r ∧ x 3=x r) ∨ (x 2=x r ∧ x 3=x r) := by
   have ar : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
   have asz : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
   rcases ar with rfl|rfl|rfl|rfl <;> rcases asz with rfl|rfl|rfl|rfl <;> omega
 rcases pair with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
 · rw [a,b]
   by_cases l : x 2≤x 3
   · exact ⟨x r,x 2,x 3,by unfold Digital.splitOK;omega,by omega⟩
   · exact ⟨x r,x 3,x 2,by unfold Digital.splitOK;omega,by omega⟩
 · rw [a,b]
   by_cases l : x 1≤x 3
   · exact ⟨x r,x 1,x 3,by unfold Digital.splitOK;omega,by omega⟩
   · exact ⟨x r,x 3,x 1,by unfold Digital.splitOK;omega,by omega⟩
 · rw [a,b]
   by_cases l : x 1≤x 2
   · exact ⟨x r,x 1,x 2,by unfold Digital.splitOK;omega,by omega⟩
   · exact ⟨x r,x 2,x 1,by unfold Digital.splitOK;omega,by omega⟩
 · rw [a,b]
   by_cases l : x 0≤x 3
   · exact ⟨x r,x 0,x 3,by unfold Digital.splitOK;omega,by omega⟩
   · exact ⟨x r,x 3,x 0,by unfold Digital.splitOK;omega,by omega⟩
 · rw [a,b]
   by_cases l : x 0≤x 2
   · exact ⟨x r,x 0,x 2,by unfold Digital.splitOK;omega,by omega⟩
   · exact ⟨x r,x 2,x 0,by unfold Digital.splitOK;omega,by omega⟩
 · rw [a,b]
   by_cases l : x 0≤x 1
   · exact ⟨x r,x 0,x 1,by unfold Digital.splitOK;omega,by omega⟩
   · exact ⟨x r,x 1,x 0,by unfold Digital.splitOK;omega,by omega⟩
theorem rootedFour (o : Opt 2 A) : Digital.RootOpt (fun i => (A i : Int)) := by
 constructor
 · obtain ⟨t,p,e⟩ := (o 0).1
   cases t with
   | nil => change 0=A 0 at e;omega
   | node t =>
     obtain ⟨x,_,_,j,hj,e⟩ := unpack (by decide) p
     have := component (f:=x) hj;omega
 · intro i j h
   have v := branchUpper o (trio i j h).1 (satOfTight (trio i j h))
   simp [value,total] at v;omega
 intro s hs
 obtain ⟨x,t,e⟩ := branchHit (by decide) o hs
 obtain ⟨i,j,h,g,z⟩ := threeSlots A t
 exact ⟨i,j,h,g,by omega⟩
theorem digitBranch (o : Opt 2 A) (i : Nat) : (A i : Int)=Digits.A i := by
 have := Digital.rootValue _ (rootedFour o) i
 have := Digital.rootValue _ Digits.table i
 omega
theorem fourFormula (k : Nat) (p : 1≤K) (g : OrderMax 2 K M)
 (lo : 3*2^k≤2*(K+2)) (hi : K+2≤3*2^k) :
 2*(M : Int)+2=Digits.total (2^k)+Digits.total (K+2-2^k) := by
 obtain ⟨A,o⟩ := optExists (b:=2) (by decide)
 obtain ⟨ub,i,j,l,h,e⟩ := Digits.splitValue K k p lo hi
 obtain ⟨x,t,z⟩ := centerHit (by decide) p o g
 obtain ⟨r,s,u,f,d⟩ := fourSlots A t
 have a := ub r s u f
 have m := centerUpper (by decide) o g (quartet i j l h).1
 simp [value,total] at m
 simp only [Digital.size,←digitBranch o] at e a
 change value 3 A x=M at z
 rw [d] at z
 omega
theorem scale (p : 1≤K) : ∃ k : Nat, 3*2^k≤2*(K+2) ∧ 2*(K+2)<3*2^(k+1) := by
 induction K with
 | zero => omega
 | succ K ih =>
   by_cases z : K=0
   · subst K; exact ⟨1,by decide⟩
   obtain ⟨k,a,h⟩ := ih (by omega)
   by_cases l : 2*(K+1+2)<3*2^(k+1)
   · exact ⟨k,by omega,l⟩
   refine ⟨k+1,by omega,?_⟩
   rw [Nat.pow_succ _ (k+1)]
   omega
theorem fourTree (p : 1≤K) : ∃ M k : Nat, OrderMax 2 K M ∧
 3*2^k≤2*(K+2) ∧ 2*(K+2)<3*2^(k+1) ∧
 2*(M : Int)+2=Digits.total (2^k)+Digits.total (K+2-2^k) := by
 obtain ⟨M,g⟩ := getMax (b:=2) (by decide) p
 obtain ⟨k,a,h⟩ := scale p
 refine ⟨M,k,g,a,h,fourFormula k p g a ?_⟩
 rw [Nat.pow_succ] at h;omega
end Extremal
