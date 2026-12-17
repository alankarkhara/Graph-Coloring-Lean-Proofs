import Std
open Classical
namespace Extension
-- Branches of any finite depth with arbitrary branching index I.
variable {C I : Type}
inductive Tree (C I : Type) where
| leaf (color : C)
| node (port : C) (child : I → Tree C I)
def label : Tree C I → C
| .leaf c => c
| .node c _ => c
def valid : Tree C I → Prop
| .leaf _ => True
| .node c t => (∀ x, x = c ↔ ∀ i, x ≠ label (t i)) ∧ ∀ i, valid (t i)
def fits : Tree C I → C → Prop
| .leaf c,x => x ≠ c
| .node _ t,x => ∃ y, y ≠ x ∧ ∀ i, fits (t i) y
theorem branch (t : Tree C I) (h : valid t) (x : C) : fits t x ↔ x ≠ label t := by
 induction t generalizing x with
 | leaf => exact Iff.rfl
 | node c t ih =>
   obtain ⟨cover,good⟩ := h
   constructor
   · rintro ⟨y,ne,k⟩
     have e := (cover y).mpr (fun i => (ih i (good i) y).mp (k i))
     exact fun eq => ne (e.trans eq.symm)
   · intro ne
     exact ⟨c, Ne.symm ne, fun i => (ih i (good i) c).mpr ((cover c).mp rfl i)⟩
theorem obstruction (t : C → Tree C I) (h : ∀ x, valid (t x))
    (k : ∀ x, label (t x) = x) : ¬ ∃ x, ∀ y, fits (t y) x := by
 rintro ⟨x,f⟩
 exact (branch _ (h x) x).mp (f x) (k x).symm
#print axioms obstruction
end Extension
namespace Projection
variable {V C : Type}
def agree (S : V → Prop) (x y : V → C) := ∀ v, S v → x v = y v
def express (R : (V → C) → Prop) (ok : (V → Prop) → Prop) :=
 ∃ P : (V → Prop) → (V → C) → Prop,
  (∀ S x y, agree S x y → P S x → P S y) ∧
  (∀ x, R x ↔ ∀ S, ok S → P S x)
theorem witness (R : (V → C) → Prop) (ok : (V → Prop) → Prop) :
 express R ok ↔ ∀ x, ¬ R x → ∃ S, ok S ∧ ∀ y, R y → ¬ agree S x y := by
 constructor
 · rintro ⟨P,h,e⟩ x bad
   have g : ¬ ∀ S, ok S → P S x := fun a => bad ((e x).mpr a)
   obtain ⟨S,hs⟩ := Classical.not_forall.mp g
   have o : ok S := by
     apply Classical.byContradiction
     intro hn
     exact hs (fun a => False.elim (hn a))
   exact ⟨S,o,fun y r a => hs (fun _ => h S y x (fun v z => (a v z).symm) ((e y).mp r S o))⟩
 · intro h
   refine ⟨fun S x => ∃ y, R y ∧ agree S x y, ?_, ?_⟩
   · rintro S x y a ⟨z,r,b⟩
     exact ⟨z,r,fun v u => (a v u).symm.trans (b v u)⟩
   · intro x
     constructor
     · exact fun r _ _ => ⟨x,r,fun _ _ => rfl⟩
     · intro p
       apply Classical.byContradiction
       intro n
       obtain ⟨S,o,d⟩ := h x n
       obtain ⟨y,r,a⟩ := p S o
       exact d y r a
#print axioms witness
end Projection
namespace Repair
variable {V : Type}
def good (E : V → V → Prop) (m : V → Bool) :=
 ∃ f : V → Fin 3, (∀ i j, E i j → f i ≠ f j) ∧
   ∀ i, f i = 2 ∨ f i = (if m i then 1 else 0)
theorem exactRepair (E : V → V → Prop) (m : V → Bool) (S : V → Prop) :
 (∃ t, good E t ∧ ∀ i, ¬ S i → t i = m i) ↔
 ∃ f : V → Fin 3, (∀ i j, E i j → f i ≠ f j) ∧
   ∀ i, ¬ S i → f i = 2 ∨ f i = (if m i then 1 else 0) := by
 constructor
 · rintro ⟨t,⟨f,h,k⟩,e⟩
   exact ⟨f,h,fun i n => by rw [← e i n]; exact k i⟩
 · rintro ⟨f,h,k⟩
   refine ⟨fun i => if S i then decide (f i = 1) else m i, ⟨f,h,?_⟩,?_⟩
   · intro i
     by_cases a : S i
     · simp only [if_pos a]
       exact (show ∀ x : Fin 3, x = 2 ∨ x = (if decide (x = 1) then 1 else 0) by decide) (f i)
     · simp only [if_neg a]
       exact k i a
   · intro i n
     exact if_neg n
#print axioms exactRepair
end Repair
namespace Masks
-- An ordered triple of nonempty classes represented by a surjective map.
abbrev C := Fin 3
variable {V : Type}
def admits (p : V → C) (m : V → Prop) :=
 ∃ i j : C, i ≠ j ∧ (∀ x, p x = i → m x) ∧ (∀ x, p x = j → ¬m x)
theorem small : ∀ f : C → C, (∀ i j, f i = f j → i = j) → ∀ k, ∃ i, f i = k := by
 intro f h k
 have all : ∀ a b c z : C, a ≠ b → b ≠ c → a ≠ c → a = z ∨ b = z ∨ c = z := by decide
 rcases all (f 0) (f 1) (f 2) k (fun e => (by decide : (0:C) ≠ 1) (h _ _ e)) (fun e => (by decide : (1:C) ≠ 2) (h _ _ e)) (fun e => (by decide : (0:C) ≠ 2) (h _ _ e)) with e|e|e
 · exact ⟨0,e⟩
 · exact ⟨1,e⟩
 · exact ⟨2,e⟩
theorem recover (p r : V → C) (hp : ∀ i, ∃ x, p x = i)
    (sub : ∀ m, admits r m → admits p m) :
    ∀ x y, r x = r y ↔ p x = p y := by
 have h : ∀ i, ∃ j, ∀ x, p x = j → r x = i := by
   intro i
   obtain ⟨j,k,_,hj,_⟩ := sub (fun x => r x = i)
     ⟨i,if i = 0 then 1 else 0,by split <;> simp_all,fun _ e => e,
       fun x a b => by rw [b] at a; split at a <;> simp_all⟩
   exact ⟨j,hj⟩
 let f := fun i => Classical.choose (h i)
 have t : ∀ i x, p x = f i → r x = i := fun i => Classical.choose_spec (h i)
 have inj : ∀ i j, f i = f j → i = j := by
   intro i j eq
   obtain ⟨x,hx⟩ := hp (f i)
   exact (t i x hx).symm.trans (t j x (hx.trans eq))
 have e : ∀ x, p x = f (r x) := by
   intro x
   obtain ⟨i,hi⟩ := small f inj (p x)
   rw [t i x hi.symm]; exact hi.symm
 intro x y
 rw [e x,e y]
 exact ⟨fun hxy => congrArg f hxy,inj _ _⟩
#print axioms recover
end Masks
