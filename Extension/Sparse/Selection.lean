import Splice
import Tail
namespace Selection
open Expansion Splice Classical
variable {V : Type}

theorem avoid (xs : List V) (P : Nat → V → Prop) (k : Nat)
 (h : Tail.total (fun s => count xs (P s)) k < xs.length) :
 ∃ x ∈ xs, ∀ s, 0 < s → s ≤ k → ¬ P s x := by
 apply Classical.byContradiction; intro bad
 have all : ∀ x ∈ xs, ∃ s, 0 < s ∧ s ≤ k ∧ P s x := by
   intro x hx
   apply Classical.byContradiction; intro z
   exact bad ⟨x,hx,fun s a b c => z ⟨s,a,b,c⟩⟩
 suffices xs.length ≤ Tail.total (fun s => count xs (P s)) k by omega
 clear h bad
 induction xs with
 | nil => exact Nat.zero_le _
 | cons x xs ih =>
   obtain ⟨s,hs,hk,p⟩ := all x (by simp)
   have u := ih (fun y hy => all y (by simp [hy]))
   have aux : ∀ i, Tail.total (fun j => count xs (P j)) i + (if s ≤ i then 1 else 0) ≤
       Tail.total (fun j => count (x::xs) (P j)) i := by
     intro i
     induction i with
     | zero => simp [Tail.total, Nat.not_le.mpr hs]
     | succ i a =>
       simp only [Tail.total, count, total] at a ⊢
       by_cases e : s = i+1
       · subst s
         have eq : mark (P (i+1)) x = 1 := by simp [mark,p]
         rw [eq]
         split at a <;> split <;> omega
       split at a <;> split <;> omega
   have v := aux k
   rw [if_pos hk] at v
   simp only [List.length_cons]
   omega

def Bad (vs : List V) (s : Nat) (E : V → V → Prop) :=
 ∃ U, count vs U = s ∧ 11*s < 5*arcs vs E U U + 10

theorem extract (vs : List V) (F : List (V → V → Prop)) (side : V → Bool)
 (d k : Nat) (A : Nat → Nat → Nat)
 (reg : ∀ E ∈ F, Regular vs side d 10 E)
 (hn : 0 < vs.length) (hd : 0 < d) (hm : 0 < F.length)
 (small : 12*d*(72*d)^20*k ≤ vs.length)
 (forest : ∀ s, 0 < s → s ≤ k → s < 10 → count F (Bad vs s) = 0)
 (base : ∀ s, 10 ≤ s → s ≤ k → A s 0 = F.length)
 (exchange : ∀ s, 10 ≤ s → s ≤ k → ∀ i, i < s+s/10 →
   (i+1)*vs.length*A s (i+1) ≤ 4*d*s^2*A s i)
 (cover : ∀ s, 10 ≤ s → s ≤ k →
   count F (Bad vs s) ≤ Tail.choose vs.length s*A s (s+s/10)) :
 ∃ E ∈ F, Regular vs side d 10 E ∧ Sparse vs E k := by
 have h := Tail.fewerPairs vs.length d F.length k (fun s => count F (Bad vs s))
   A hn hd hm small forest base exchange cover
 obtain ⟨E,e,g⟩ := avoid F (Bad vs) k h
 exact ⟨E,e,reg E e,fun U a b => Nat.le_of_not_gt (fun t => g _ b a ⟨U,rfl,t⟩)⟩
end Selection
#print axioms Selection.extract

namespace Selection
open Expansion
variable {G : Type}
theorem sumOn (F : List G) (f g : G → Nat) (h : ∀ x ∈ F, f x ≤ g x) :
 total f F ≤ total g F := by
 induction F with
 | nil => exact Nat.le_refl _
 | cons x xs ih =>
   exact Nat.add_le_add (h x (by simp)) (ih (fun y e => h y (by simp [e])))

-- W counts directed exchanges with multiplicity, scaled to clear denominators.
theorem doubleCount (F : List G) (P Q : G → Prop) (W : G → G → Nat)
 (i n d s : Nat)
 (outgoing : ∀ x ∈ F, i*n*mark P x ≤ total (W x) F)
 (incoming : ∀ y ∈ F, total (fun x => W x y) F ≤ 4*d*s^2*mark Q y) :
 i*n*count F P ≤ 4*d*s^2*count F Q := by
 unfold count
 rw [← scale, ← scale]
 have a := sumOn F _ _ outgoing
 rw [transpose F F W] at a
 exact Nat.le_trans a (sumOn F _ _ incoming)
end Selection
#print axioms Selection.doubleCount
