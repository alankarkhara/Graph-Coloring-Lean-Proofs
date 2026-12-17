import Std
open Classical
namespace Extremal
-- b = q-2. Child 0 is the smallest message. The remaining b are retained.
def total (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => total f n + f n
theorem monotone {f g : Nat → Nat} {n : Nat}
 (le : ∀ i, i < n → f i ≤ g i) : total f n ≤ total g n := by
 induction n with
 | zero => exact Nat.le_refl _
 | succ n ih =>
   exact Nat.add_le_add (ih fun i h => le i (by omega)) (le n (by omega))
theorem component {f : Nat → Nat} {n i : Nat} (hi : i < n) : f i ≤ total f n := by
 induction n with
 | zero => omega
 | succ n ih =>
   rw [total]
   by_cases e : i = n
   · subst i; omega
   · have z := ih (by omega); omega

structure Allowed (b K s : Nat) (x : Nat → Nat) : Prop where
 low : ∀ i, i < b → x 0 ≤ x (i+1)
 root : s = 1 + total (fun i => x (i+1)) b
 cap : s + x 0 ≤ K

theorem smaller {b K s : Nat} {x : Nat → Nat} (pos : 0 < b)
 (h : Allowed b K s x) (i : Nat) (hi : i < b+1) : x i < s := by
 have e := h.root
 cases i with
 | zero =>
   have p : x 0 ≤ x 1 := h.low 0 pos
   have t : x 1 ≤ total (fun j => x (j+1)) b := component (n:=b) (f:=fun j => x (j+1)) (i:=0) pos
   omega
 | succ i =>
   have t : x (i+1) ≤ total (fun j => x (j+1)) b := component (n:=b) (f:=fun j => x (j+1)) (i:=i) (by omega)
   omega

-- Derivation trees record the attached size s and actual order n separately.
inductive Realizes (b K : Nat) : Nat → Nat → Prop where
 | empty : Realizes b K 0 0
 | grow {s : Nat} (x n : Nat → Nat) (a : Allowed b K s x)
   (kids : ∀ i, i < b+1 → Realizes b K (x i) (n i)) :
   Realizes b K s (1 + total n (b+1))

def value (b : Nat) (F x : Nat → Nat) := 1 + total (fun i => F (x i)) (b+1)
structure Table (b K : Nat) (F : Nat → Nat) : Prop where
 zero : F 0 = 0
 upper : ∀ s x, Allowed b K s x → value b F x ≤ F s
 choice : ∀ s, 0 < s → s ≤ K → ∃ x, Allowed b K s x ∧ value b F x = F s

theorem upperBound {b K : Nat} {F : Nat → Nat} (t : Table b K F)
 {s n : Nat} (h : Realizes b K s n) : n ≤ F s := by
 induction h with
 | empty => exact Nat.zero_le _
 | grow x n a _kids ih =>
   exact Nat.le_trans (Nat.add_le_add_left (monotone ih) 1) (t.upper _ x a)

theorem attainable {b K : Nat} {F : Nat → Nat} (pos : 0 < b)
 (t : Table b K F) (s : Nat) (hs : s ≤ K) : Realizes b K s (F s) := by
 induction s using Nat.strongRecOn with
 | ind s ih =>
   by_cases h : s = 0
   · rw [h,t.zero]; exact .empty
   obtain ⟨x,a,e⟩ := t.choice s (by omega) hs
   rw [← e]
   apply Realizes.grow x (fun i => F (x i)) a
   intro i hi
   have m := smaller pos a i hi
   exact ih _ m (by omega)

theorem global {b K M : Nat} {F : Nat → Nat} (pos : 0 < b)
 (t : Table b K F) (bound : ∀ s, s < K → F s ≤ M)
 (hit : ∃ s, s < K ∧ F s = M) :
 (∀ s n, s < K → Realizes b K s n → 1+n ≤ 1+M) ∧
 (∃ s, s < K ∧ Realizes b K s M) := by
 constructor
 · exact fun s n h r => Nat.add_le_add_left (Nat.le_trans (upperBound t r) (bound s h)) 1
 · obtain ⟨s,h,e⟩ := hit
   exact ⟨s,h,e ▸ attainable pos t s (by omega)⟩
#print axioms upperBound
#print axioms attainable
#print axioms global
end Extremal

namespace Extremal
open Classical
theorem boundedMax (P : Nat → Prop) (B : Nat) (w : ∃ n, n ≤ B ∧ P n) :
 ∃ n, P n ∧ ∀ j, j ≤ B → P j → j ≤ n := by
 induction B with
 | zero =>
   obtain ⟨n,_,p⟩ := w
   exact ⟨n,p,by intros; omega⟩
 | succ B ih =>
   by_cases a : P (B+1)
   · exact ⟨_,a,fun _ h _ => h⟩
   have small : ∀ j, j ≤ B+1 → P j → j ≤ B := by
     intro j l p
     have ne : j ≠ B+1 := fun e => a (e ▸ p)
     omega
   obtain ⟨n,l,p⟩ := w
   obtain ⟨k,h,u⟩ := ih ⟨_,small n l p,p⟩
   exact ⟨_,h,fun j b r => u j (small j b r) r⟩

def crude (b : Nat) : Nat → Nat
 | 0 => 0
 | s+1 => 1 + total (fun _ => crude b s) (b+1)

theorem increasing (b s t : Nat) (h : s ≤ t) : crude b s ≤ crude b t := by
 induction t generalizing s with
 | zero => have z : s = 0 := by omega
           rw [z];exact Nat.le_refl _
 | succ t ih =>
   cases s with
   | zero => exact Nat.zero_le _
   | succ s =>
     rw [crude,crude]
     exact Nat.add_le_add_left (monotone fun _ _ => ih s (by omega)) 1

theorem bound {b K s n : Nat} (pos : 0 < b) (r : Realizes b K s n) :
 n ≤ crude b s := by
 induction r with
 | empty => exact Nat.zero_le _
 | @grow s x n a _ ih =>
   cases s with
   | zero => have := a.root; omega
   | succ s =>
     rw [crude]
     apply Nat.add_le_add_left
     apply monotone
     intro i h
     exact Nat.le_trans (ih i h) (increasing b (x i) s (Nat.le_of_lt_succ (smaller pos a i h)))

theorem someTree {b K : Nat} (pos : 0 < b) (s : Nat) (hs : s ≤ K) :
 ∃ n, Realizes b K s n := by
 induction s with
 | zero => exact ⟨0,.empty⟩
 | succ s ih =>
   obtain ⟨n,r⟩ := ih (by omega)
   let x := fun i : Nat => if i = b then s else 0
   let y := fun i : Nat => if i = b then n else 0
   have z : x 0 = 0 := if_neg (by omega)
   have zero (j : Nat) (h : j < b) : total (fun i => x (i+1)) j = 0 := by
     induction j with
     | zero => rfl
     | succ j ih => rw [total,ih (by omega)];simp [x,show j+1 ≠ b by omega]
   have a : Allowed b K (s+1) x := by
     constructor
     · intros;rw [z];omega
     · have e : total (fun i => x (i+1)) b = s := by
         obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
         rw [h,total,zero k (by omega)]
         simp [x,h]
       omega
     · rw [z];omega
   refine ⟨_,Realizes.grow x y a ?_⟩
   intro i _
   by_cases e : i = b
   · simpa [x,y,e] using r
   · simp only [x,y,if_neg e];exact .empty

theorem optimalTable {b K : Nat} (pos : 0 < b) : ∃ F, Table b K F := by
 have opt (s : Nat) : ∃ m, s ≤ K → Realizes b K s m ∧ ∀ n, Realizes b K s n → n ≤ m := by
   by_cases e : s ≤ K
   · obtain ⟨n,r⟩ := someTree pos s e
     obtain ⟨m,p,u⟩ := boundedMax (Realizes b K s) (crude b s) ⟨n,bound pos r,r⟩
     exact ⟨m,fun _ => ⟨p,fun j t => u j (bound pos t) t⟩⟩
   · exact ⟨0,fun l => False.elim (e l)⟩
 let F := fun s => choose (opt s)
 have correct (s : Nat) (h : s ≤ K) : Realizes b K s (F s) ∧
     ∀ n, Realizes b K s n → n ≤ F s := choose_spec (opt s) h
 have up (s : Nat) (x : Nat → Nat) (a : Allowed b K s x) : value b F x ≤ F s := by
   have h := a.cap
   apply (correct s (by omega)).2
   apply Realizes.grow x (fun i => F (x i)) a
   intro i hi
   have := smaller pos a i hi
   exact (correct _ (by omega)).1
 refine ⟨F,?_,up,?_⟩
 · have h := bound pos (correct 0 (Nat.zero_le _)).1
   rw [crude] at h
   omega
 · intro s p h
   have get (n : Nat) (r : Realizes b K s n) : ∃ x, Allowed b K s x ∧ n ≤ value b F x := by
     cases r with
     | empty => omega
     | grow x n a kids =>
       refine ⟨x,a,Nat.add_le_add_left (monotone ?_) 1⟩
       intro i hi
       have := smaller pos a i hi
       exact (correct _ (by omega)).2 _ (kids i hi)
   obtain ⟨x,a,l⟩ := get _ (correct s h).1
   exact ⟨x,a,Nat.le_antisymm (up s x a) l⟩
#print axioms optimalTable
end Extremal
