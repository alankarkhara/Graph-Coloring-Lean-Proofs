import Std
namespace Tail
def fac : Nat → Nat
| 0 => 1
| k+1 => (k+1)*fac k

theorem growth (n k : Nat) (h : k ≤ n) :
 (n+1)^k*(n*n) ≤ n^k*(n*n+k*n+k*k) := by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [Nat.pow_succ, Nat.pow_succ]
   have a := Nat.mul_le_mul_left (n+1) (ih (by omega))
   rw [← Nat.mul_assoc,Nat.mul_comm (n+1) ( (n+1)^k)] at a
   apply Nat.le_trans a
   rw [← Nat.mul_assoc (n+1),Nat.mul_comm (n+1) (n^k),Nat.mul_assoc,Nat.mul_assoc]
   apply Nat.mul_le_mul_left
   have b := Nat.mul_le_mul_left k (show k ≤ n by omega)
   simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at b ⊢
   omega

theorem step (n : Nat) : (n+1)^n ≤ 3*n^n := by
 cases n with
 | zero => decide
 | succ m =>
   apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m))
   rw [Nat.mul_comm ((m+1)*(m+1)), Nat.mul_comm ((m+1)*(m+1))]
   exact Nat.le_trans (growth _ _ (Nat.le_refl _)) (by
     rw [Nat.mul_assoc 3, Nat.mul_add,Nat.mul_add]; omega)

theorem factorial (n : Nat) : n^n ≤ 3^n*fac n := by
 induction n with
 | zero => decide
 | succ n ih =>
   rw [Nat.pow_succ,Nat.pow_succ,fac]
   apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (step n) (Nat.mul_le_mul_left 3 ih)))
   simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm];exact Nat.le_refl _

theorem iterate (A : Nat → Nat) (n C j : Nat)
 (h : ∀ i, i < j → (i+1)*n*A (i+1) ≤ C*A i) :
 fac j*n^j*A j ≤ C^j*A 0 := by
 induction j with
 | zero => simp [fac]
 | succ j ih =>
   rw [fac,Nat.pow_succ,Nat.pow_succ]
   have a := Nat.mul_le_mul_left (fac j*n^j) (h j (by omega))
   have b := Nat.mul_le_mul_left C (ih (fun i l => h i (by omega)))
   simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at a b ⊢
   exact Nat.le_trans a b

def choose : Nat → Nat → Nat
| _, 0 => 1
| 0, _+1 => 0
| n+1, k+1 => choose n k + choose n (k+1)

theorem mark (n k : Nat) : (k+1)*choose (n+1) (k+1) = (n+1)*choose n k := by
 induction n generalizing k with
 | zero => cases k <;> simp [choose]
 | succ n ih =>
   rw [choose,Nat.mul_add,ih k]
   cases k with
   | zero => simp [choose,Nat.add_mul];omega
   | succ k =>
     rw [Nat.add_mul (k+1) 1,ih k,choose,Nat.add_mul (n+1) 1]
     simp only [Nat.mul_add,Nat.one_mul];omega

theorem subsets (n s : Nat) : fac s*choose n s ≤ n^s := by
 induction s generalizing n with
 | zero => simp [fac,choose]
 | succ s ih =>
   cases n with
   | zero => simp [choose]
   | succ n =>
     rw [fac,Nat.mul_comm (s+1), Nat.mul_assoc,mark,Nat.mul_left_comm,Nat.pow_succ,Nat.mul_comm _ (n+1)]
     exact Nat.mul_le_mul_left _ (Nat.le_trans (ih n) (Nat.pow_le_pow_left (by omega) _))

theorem pairs (n s d r b : Nat) (A : Nat → Nat) (hn : 0 < n) (hs : 0 < s)
 (h : ∀ i, i < s+r → (i+1)*n*A (i+1) ≤ 4*d*s^2*A i)
 (p : b ≤ choose n s*A (s+r)) :
 n^r*b ≤ (36*d)^s*(12*d*s)^r*A 0 := by
 have u := Nat.mul_le_mul_right (choose n s) (factorial s)
 have v := Nat.mul_le_mul_left (3^s) (subsets n s)
 rw [Nat.mul_assoc] at u
 have a := Nat.le_trans u v
 have l := Nat.le_trans (Nat.pow_le_pow_left (show s ≤ s+r by omega) (s+r)) (factorial (s+r))
 have m := Nat.mul_le_mul_right (n^(s+r)*A (s+r)) l
 have t := Nat.mul_le_mul_left (3^(s+r)) (iterate A n (4*d*s^2) (s+r) h)
 simp only [Nat.mul_assoc] at m t
 have w := Nat.mul_le_mul a (Nat.le_trans m t)
 apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hs : 0 < s^s)
   (Nat.pow_pos hs : 0 < s^(s+r))) (Nat.pow_pos hn : 0 < n^s))
 apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ p))
 rw [show 36*d = 3*3*(4*d) by omega,show 12*d*s = 3*(4*d)*s by simp only [← Nat.mul_assoc]]
 simp only [Nat.pow_add,Nat.mul_pow,Nat.pow_succ s 1,Nat.pow_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at w ⊢
 exact w
theorem decay {d b M n s r : Nat} (hd : 0 < d) (hn : 0 < n) (hr : s ≤ 20*r)
 (small : 12*d*(72*d)^20*s ≤ n)
 (bound : n^r*b ≤ (36*d)^s*(12*d*s)^r*M) : 2^s*b ≤ M := by
 have h : (72*d)^s ≤ ((72*d)^20)^r := by
   rw [← Nat.pow_mul];exact Nat.pow_le_pow_right (by omega) hr
 have l := Nat.mul_le_mul_right M (Nat.mul_le_mul_right ((12*d*s)^r) h)
 have w := Nat.mul_le_mul_right M (Nat.pow_le_pow_left small r)
 apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn : 0 < n^r)
 calc
   _ = 2^s*(n^r*b) := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
   _ ≤ _ := Nat.mul_le_mul_left _ bound
   _ = (72*d)^s*(12*d*s)^r*M := by
     rw [show 72*d = 2*(36*d) by omega,Nat.mul_pow 2];simp only [Nat.mul_assoc]
   _ ≤ _ := l
   _ ≤ _ := by simpa only [Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using w


def total (b : Nat → Nat) : Nat → Nat
| 0 => 0
| k+1 => total b k + b (k+1)

theorem sumBound (b : Nat → Nat) (M k : Nat)
 (h : ∀ s, 0 < s → s ≤ k → 2^s*b s ≤ M) :
 2^k*total b k + M ≤ 2^k*M := by
 induction k with
 | zero => simp [total]
 | succ k ih =>
   have l := ih (fun s a c => h s a (by omega))
   have u := h (k+1) (by omega) (by omega)
   rw [total,Nat.mul_add]
   rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at *
   omega

theorem fewerPairs (n d M k : Nat) (b : Nat → Nat) (A : Nat → Nat → Nat)
 (hn : 0 < n) (hd : 0 < d) (hm : 0 < M)
 (small : 12*d*(72*d)^20*k ≤ n)
 (forest : ∀ s, 0 < s → s ≤ k → s < 10 → b s = 0)
 (base : ∀ s, 10 ≤ s → s ≤ k → A s 0 = M)
 (exchange : ∀ s, 10 ≤ s → s ≤ k → ∀ i, i < s+s/10 →
   (i+1)*n*A s (i+1) ≤ 4*d*s^2*A s i)
 (cover : ∀ s, 10 ≤ s → s ≤ k → b s ≤ choose n s*A s (s+s/10)) :
 total b k < M := by
 have h : ∀ s, 0 < s → s ≤ k → 2^s*b s ≤ M := by
   intro s hs sk
   by_cases l : s < 10
   · simp [forest s hs sk l]
   have g : 10 ≤ s := by omega
   have a := pairs n s d (s/10) (b s) (A s) hn hs (exchange s g sk) (cover s g sk)
   rw [base s g sk] at a
   exact decay hd hn (by omega) (Nat.le_trans (Nat.mul_le_mul_left _ sk) small) a
 have v := sumBound b M k h
 apply Classical.byContradiction
 intro z
 have := Nat.mul_le_mul_left (2^k) (show M ≤ total b k by omega)
 omega
end Tail
#print axioms Tail.fewerPairs
