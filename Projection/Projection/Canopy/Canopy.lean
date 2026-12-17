import Std
namespace Canopy
abbrev C := Fin 3
abbrev Row := C → Prop
def step (S L : Row) : Row := fun c => L c ∧ ∃ p, S p ∧ p ≠ c
def reaches (S : Row) : List Row → Row
 | [] => S
 | L :: ls => reaches (step S L) ls
def trail (x : C) : List Row → C → Prop
 | [], z => x = z
 | L :: ls, z => ∃ y, L y ∧ x ≠ y ∧ trail y ls z
theorem dp (S : Row) (ls : List Row) (z : C) :
    reaches S ls z ↔ ∃ x, S x ∧ trail x ls z := by
 induction ls generalizing S with
 | nil => simp [reaches,trail]
 | cons L ls ih =>
   rw [reaches,ih]
   constructor
   · rintro ⟨y,⟨ly,x,sx,ne⟩,t⟩
     exact ⟨x,sx,y,ly,ne,t⟩
   · rintro ⟨x,sx,y,ly,ne,t⟩
     exact ⟨y,⟨ly,x,sx,ne⟩,t⟩
theorem reset (S L : Row) (a b : C) (ha : S a) (hb : S b) (h : a ≠ b) :
    step S L = L := by
 funext c
 apply propext
 constructor
 · exact fun k => k.1
 · intro lc
   by_cases eq : a = c
   · exact ⟨lc,b,hb,fun e => h (eq.trans e.symm)⟩
   · exact ⟨lc,a,ha,eq⟩
theorem force (a b : C) (ne : a ≠ b) :
    step (fun x => x = a) (fun x => x = a ∨ x = b) = (fun x => x = b) := by
 funext x
 apply propext
 constructor
 · rintro ⟨h,y,rfl,hy⟩
   exact h.resolve_left (Ne.symm hy)
 · intro h
   exact ⟨Or.inr h,a,rfl,fun e => ne (e.trans h)⟩
theorem conflict (a : C) : ¬ ∃ z, step (fun x => x = a) (fun x => x = a) z := by
 rintro ⟨z,h,y,e,n⟩
 exact n (e.trans h.symm)
theorem width (k : Nat) (h : 2 ≤ k) : 2 + (k-2) + 2 = k+2 := by omega
#print axioms dp
#print axioms reset
#print axioms force
#print axioms conflict
#print axioms width
end Canopy
