import Kernels
namespace Extension
variable {q : Nat}
-- A terminal is an exterior vertex. Each nonterminal has one parent and q children.
inductive Shape (q : Nat) where
| terminal
| fork (f : Fin q → Shape q)
def skipColor (a : Fin (q+1)) (i : Fin q) : Fin (q+1) :=
 if i.val<a.val then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩
theorem avoids (a : Fin (q+1)) (i : Fin q) : skipColor a i ≠ a := by
 unfold skipColor; split <;> simp [Fin.ext_iff] <;> omega
theorem covers (a x : Fin (q+1)) (h : x≠a) : ∃ i, skipColor a i=x := by
 simp [Fin.ext_iff] at h
 by_cases u : x.val<a.val
 · exact ⟨⟨x.val,by omega⟩,by simp [skipColor,u]⟩
 refine ⟨⟨x.val-1,by omega⟩,?_⟩
 unfold skipColor; split <;> simp [Fin.ext_iff] at * <;> omega
def paint : Shape q → Fin (q+1) → Tree (Fin (q+1)) (Fin q)
| .terminal,a => .leaf a
| .fork f,a => .node a (fun i => paint (f i) (skipColor a i))
theorem marked (t : Shape q) (a) : label (paint t a)=a := by cases t <;> rfl
theorem soundPaint (t : Shape q) (a) : valid (paint t a) := by
 induction t generalizing a with
 | terminal => trivial
 | fork f ih =>
   simp only [paint,valid,marked]
   refine ⟨?_,fun i => ih i _⟩
   intro x
   constructor
   · rintro rfl i; exact Ne.symm (avoids _ _)
   intro h
   apply Classical.byContradiction
   intro ne
   obtain ⟨i,e⟩ := covers a x ne
   exact h i e.symm
theorem blockEveryShape (f : Fin (q+1) → Shape q) :
 ¬ ∃ a, ∀ i, fits (paint (f i) i) a :=
 obstruction _ (fun i => soundPaint (f i) i) (fun i => marked (f i) i)
end Extension

namespace Exterior
abbrev Color := Fin 3
theorem third (a b : Color) : ∃ c : Color, c ≠ a ∧ c ≠ b := by
 have h : ∀ x y : Color, (0≠x ∧ 0≠y) ∨ (1≠x ∧ 1≠y) ∨ (2≠x ∧ 2≠y) := by decide
 rcases h a b with t|t|t
 · exact ⟨0,t⟩
 · exact ⟨1,t⟩
 · exact ⟨2,t⟩
def PathOK (u f : Nat → Color) (n : Nat) :=
 (∀ i, i≤n → f i ≠ u i) ∧ (∀ i, i<n → f i ≠ f (i+1))
theorem greedy (u : Nat → Color) (a : Color) (p : a≠u 0) (n : Nat) :
 ∃ f, PathOK u f n ∧ f 0=a := by
 induction n with
 | zero =>
   exact ⟨fun _ => a,⟨fun i h => by rw [show i=0 by omega]; exact p,fun i h => by omega⟩,rfl⟩
 | succ n ih =>
   obtain ⟨f,⟨b,e⟩,z⟩ := ih
   obtain ⟨t,h,k⟩ := third (u (n+1)) (f n)
   refine ⟨fun i => if i=n+1 then t else f i,⟨?_,?_⟩,by simpa using z⟩
   · intro i hi; dsimp; split
     · subst i; exact h
     exact b _ (by omega)
   intro i hi
   simp only [if_neg (show i≠n+1 by omega)]
   split
   · rw [show i=n by omega]; exact Ne.symm k
   exact e i (by omega)
theorem cycle (u : Nat → Color) (n : Nat) (p : u n≠u 0) :
 ∃ f, PathOK u f n ∧ f n≠f 0 := by
 obtain ⟨f,h,z⟩ := greedy u (u n) p n
 exact ⟨f,h,by rw [z]; exact h.1 n (by omega)⟩
theorem singleton {B : Type} (color : B → Color) (inj : ∀ x y, color x=color y → x=y)
 (touch : Nat → B) (n : Nat) (e : touch n ≠ touch 0) :
 ∃ f, PathOK (fun i => color (touch i)) f n ∧ f n≠f 0 :=
 cycle _ n (fun p => e (inj _ _ p))
theorem alternating (side : Nat → Bool) (n : Nat)
 (e : ∀ i, i<2*n → side i≠side (i+1)) : side (2*n)=side 0 := by
 induction n with
 | zero => rfl
 | succ n ih =>
   have u := ih (fun i h => e i (by omega))
   have a := e (2*n) (by omega)
   have b := e (2*n+1) (by omega)
   rw [Nat.mul_succ,←u]
   cases h : side (2*n) <;> cases g : side (2*n+1) <;> simp_all
theorem oddEnds (side : Nat → Bool) (n : Nat)
 (e : ∀ i, i<2*n → side i≠side (i+1)) (last : side (2*n)≠side 0) : False :=
 last (alternating side n e)
end Exterior
