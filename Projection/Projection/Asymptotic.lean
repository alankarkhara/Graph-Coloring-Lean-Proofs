import Bridge
import Power
namespace Asymptotic
open Census Extremal Power
variable {b K M W : Nat}

theorem matching (p : 1≤b) (k : 1≤K) (g : Largest (b+2) K M) : OrderMax b K M := by
 obtain ⟨N,h⟩ := getMax p k
 have l : 0<M := by
   obtain ⟨V,u,E,_,f,rfl⟩ := g.1
   exact Nat.lt_of_lt_of_le ((pos u _).mpr f.2.1) (List.length_filter_le _ _)
 have e : N=M := by
   obtain ⟨t,d,z⟩ := h.2
   apply Nat.le_antisymm
   · by_cases a : 1<N
     · exact g.2 _ ((General.candidate a).mpr ((General.equivalence k a).mpr ⟨t,d,z⟩))
     omega
   by_cases a : 1<M
   · obtain ⟨s,u,rfl⟩ := (General.equivalence k a).mp ((General.candidate a).mp g.1)
     exact h.1 s u
   omega
 rw [←e];exact h

theorem orderLaw (p : 2≤b) (k : 1≤K) :
 ∃ N,Largest (b+2) K N ∧ Under b (K-1) (N-1) ∧ Band b K N ((b+1)^3) := by
 obtain ⟨N,g⟩ := existsLargest (q:=b+2) (by omega) k
 have m := matching (by omega) k g
 exact ⟨N,g,sharp p m,band p k m⟩

theorem budgetRange (p : 2≤b) (l : b+2≤W) (e : K=(W-2)/b) :
 1≤K ∧ K≤W ∧ W≤b^3*K := by
 have m := Nat.mod_lt (W-2) (show 0<b by omega)
 have g := Nat.div_add_mod (W-2) b
 rw [←e] at g
 have k : 1≤K := by
   by_cases n : K=0
   · rw [n,Nat.mul_zero] at g;omega
   omega
 have h := Nat.mul_le_mul_right K p
 have y := Nat.mul_le_mul_left b k
 rw [Nat.mul_one] at y
 have a : 4*b≤b^3 := by
   have v := Nat.pow_le_pow_left p 2
   rw [Nat.pow_succ b 2]
   exact Nat.mul_le_mul_right _ v
 have c := Nat.mul_le_mul_right K a
 rw [Nat.mul_assoc] at c
 omega

theorem transfer (p : 2≤b) (k : 1≤K) (d : K≤W) (l : W≤b^3*K)
 (m : Band b K M ((b+1)^3)) : Band b W (b*M+2) ((b+1)^6) := by
 obtain ⟨i,f,g,r,s⟩ := m
 obtain ⟨j,a,h⟩ := interval p W (by omega)
 have u : i≤j := Nat.le_of_not_gt fun o =>
   Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans f d) h)
     (Nat.pow_le_pow_right (by omega) o)
 have v : j≤3+i := by
   have z := Nat.mul_lt_mul_of_pos_left g (Nat.pow_pos (show 0<b by omega) (n:=3))
   rw [←Nat.pow_add,←Nat.add_assoc] at z
   exact Nat.le_of_not_gt fun o =>
     Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans a l) z)
       (Nat.pow_le_pow_right (by omega) o)
 have pos : 1≤(b+1)^i := Nat.pow_pos (by omega)
 have t : M≥1 := by
   by_cases n : M=0
   · rw [n,Nat.mul_zero] at r;omega
   omega
 have y := Nat.mul_le_mul_right M p
 refine ⟨j,a,h,?_,?_⟩
 · have z := Nat.pow_le_pow_right (show 0<b+1 by omega) v
   rw [Nat.pow_add] at z
   apply Nat.le_trans z
   apply Nat.le_trans (Nat.mul_le_mul_left _ r)
   rw [←Nat.mul_assoc,←Nat.pow_add]
   exact Nat.mul_le_mul_left _ (by omega)
 have c : b+2≤(b+1)^3 := by
   have z := Nat.pow_le_pow_right (show 0<b+1 by omega) (by decide : 2≤3)
   rw [Nat.pow_succ (b+1) 1,Nat.pow_one,Nat.succ_mul] at z
   have := Nat.mul_le_mul_right (b+1) p;omega
 have a1 : b*M+2≤(b+1)^3*M := by
   have := Nat.mul_le_mul_right M c;rw [Nat.add_mul] at this;omega
 apply Nat.le_trans a1
 apply Nat.le_trans (Nat.mul_le_mul_left _ s)
 rw [←Nat.mul_assoc,←Nat.pow_add]
 exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) u)

theorem powerLaw {C : Type} (w : Universe C) (p : 2≤b) (q : w.xs.length=b+2)
 (l : b+2≤W) :
 ∃ L,Sharp w W L ∧ Band b W L ((b+1)^6) := by
 obtain ⟨N,g,s⟩ := arbitraryBudget w (by omega) W (by omega)
 rw [q,Nat.add_sub_cancel] at g s
 obtain ⟨k,d,h⟩ := budgetRange p l rfl
 exact ⟨_,s,transfer p k d h (band p k (matching (by omega) k g))⟩

theorem exponential {C : Type} (w : Universe C) (q : w.xs.length=3) (l : 3≤W) :
 ∃ L,Sharp w W L ∧ 2^(W/2)≤4*L ∧ L≤3*2^(W/2) := by
 obtain ⟨M,g,s⟩ := arbitraryBudget w (by omega) W (by omega)
 rw [q,show 3-2=1 by decide,Nat.div_one] at g
 rw [q,show 3-2=1 by decide,Nat.one_mul] at s
 obtain ⟨a,h⟩ := three (by omega) (matching (b:=1) (by decide) (by omega) g)
 refine ⟨_,s,?_,?_⟩
 · have z := Nat.pow_le_pow_right (by decide : 0<2)
     (show W/2≤(W-2-1)/2+2 by omega)
   rw [Nat.pow_add] at z;omega
 exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
end Asymptotic

namespace Asymptotic
open Census Power
-- Both inequalities are comparisons of rational cuts in logarithmic coordinates.
def Sandwich (b X Y D : Nat) :=
 (∀ d t : Nat, X^d≤b^t → Y^d≤D^d*(b+1)^t) ∧
 (∀ d t : Nat, b^t≤X^d → (b+1)^t≤D^d*Y^d)

theorem cuts {b X Y D : Nat} (p : 2≤b) (h : Band b X Y D) :
 Sandwich b X Y (D*(b+1)) := by
 obtain ⟨j,l,r,g,s⟩ := h
 constructor
 · intro d t a
   have c := Nat.le_trans (Nat.pow_le_pow_left l d) a
   rw [←Nat.pow_mul] at c
   have e : j*d≤t := Nat.le_of_not_gt fun m => Nat.not_lt_of_ge c (Nat.pow_lt_pow_of_lt p m)
   apply Nat.le_trans (Nat.pow_le_pow_left s d)
   rw [Nat.mul_pow,←Nat.pow_mul]
   exact Nat.mul_le_mul (Nat.pow_le_pow_left (by rw [Nat.mul_succ];omega) d)
     (Nat.pow_le_pow_right (by omega) e)
 intro d t a
 have c := Nat.le_trans a (Nat.pow_le_pow_left (Nat.le_of_lt r) d)
 rw [←Nat.pow_mul] at c
 have e : t≤(j+1)*d := Nat.le_of_not_gt fun m => Nat.not_lt_of_ge c (Nat.pow_lt_pow_of_lt p m)
 apply Nat.le_trans (Nat.pow_le_pow_right (show 0<b+1 by omega) e)
 rw [Nat.pow_mul,Nat.pow_succ,←Nat.mul_pow]
 apply Nat.pow_le_pow_left
 rw [Nat.mul_right_comm D (b+1) Y]
 exact Nat.mul_le_mul_right _ g

theorem singleton {b N : Nat} (g : Largest (b+2) 1 N) : N=1 := by
 have z := smallExact (q:=b+2) (K:=1) (by decide) (by omega)
 exact Nat.le_antisymm (z.2 _ g.1) (g.2 _ z.1)

theorem orderCuts {b K : Nat} (p : 2≤b) (k : 1≤K) :
 ∃ N,Largest (b+2) K N ∧ (K=1 → N=1) ∧ Under b (K-1) (N-1) ∧ Sandwich b K N ((b+1)^4) := by
 obtain ⟨N,g,s,r⟩ := orderLaw p k
 exact ⟨N,g,fun e => singleton (b:=b) (e ▸ g),s,by rw [Nat.pow_succ (b+1) 3];exact cuts p r⟩

theorem obstructionCuts {C : Type} {b W : Nat} (w : Universe C) (p : 2≤b)
 (q : w.xs.length=b+2) (l : b+2≤W) :
 ∃ L,Sharp w W L ∧ Sandwich b W L ((b+1)^7) := by
 obtain ⟨L,h,t⟩ := powerLaw w p q l
 exact ⟨L,h,by rw [Nat.pow_succ (b+1) 6];exact cuts p t⟩
end Asymptotic
