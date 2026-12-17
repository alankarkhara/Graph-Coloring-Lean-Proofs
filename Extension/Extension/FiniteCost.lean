import Locality
open Classical Locality Partial
namespace FiniteCost
variable {V : Type} {q : Nat} {E : V → V → Prop}
-- Enumerate restrictions of predicates to a finite list, with duplicates allowed.
theorem enum (vs : List V) : ∃ ps : List (V → Prop),
 ∀ p : V → Prop, ∃ t, t ∈ ps ∧ ∀ x, x ∈ vs → (t x ↔ p x) := by
 induction vs with
 | nil => exact ⟨[fun _ => False],fun _ => ⟨_,List.mem_singleton_self _,by simp⟩⟩
 | cons z l ih =>
   obtain ⟨ps,h⟩ := ih
   refine ⟨ps.map (fun t x => x = z ∨ t x) ++ ps.map (fun t x => x ≠ z ∧ t x),?_⟩
   intro p
   obtain ⟨t,m,r⟩ := h p
   by_cases a : p z
   · refine ⟨fun x => x = z ∨ t x,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨t,m,rfl⟩)),?_⟩
     intro x b
     by_cases xz : x = z
     · subst x; simp [a]
     simp [xz,r x (by simpa [xz] using b)]
   refine ⟨fun x => x ≠ z ∧ t x,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨t,m,rfl⟩)),?_⟩
   intro x b
   by_cases xz : x = z
   · subst x; simp [a]
   simp [xz,r x (by simpa [xz] using b)]
def Legal (v : V) (E : V → V → Prop) (q : Nat) (p : V → Prop) :=
 (∀ x, p x → E v x) ∧ (∃ idx : V → Fin q, Small p idx) ∧
    ∃ w : V → Fin q, Rainbow p w
theorem finiteFamily (vs : List V) (finite : ∀ x, x ∈ vs) (v : V) (E : V → V → Prop) (q : Nat) :
 ∃ n, ∃ H : Fin n → V → Prop, Tight v q E H := by
 obtain ⟨ps,h⟩ := enum vs
 let xs := ps.filter (fun p => decide (Legal v E q p))
 refine ⟨xs.length,xs.get,?_,?_⟩
 · intro i
   have b := List.get_mem xs i.val i.isLt
   have eq : decide (Legal v E q (xs.get i)) = true := (List.mem_filter.mp b).2
   have result : Legal v E q (xs.get i) := of_decide_eq_true eq
   exact result
 intro w all
 let f := fun a => Classical.choose (all a)
 have spec (a) : E v (f a) ∧ w (f a) = a := Classical.choose_spec (all a)
 let p := fun x => ∃ a, f a = x
 have legal : Legal v E q p := by
   refine ⟨?_,⟨w,?_⟩,w,fun a => ⟨f a,⟨a,rfl⟩,(spec a).2⟩⟩
   · rintro _ ⟨a,rfl⟩; exact (spec a).1
   constructor
   rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ eq
   exact congrArg f ((spec a).2.symm.trans (eq.trans (spec b).2))
 obtain ⟨t,m,r⟩ := h p
 have eq : t = p := funext fun x => propext (r x (finite x))
 subst t
 have mem : p ∈ xs := List.mem_filter.mpr ⟨m,decide_eq_true legal⟩
 obtain ⟨i,k⟩ := List.mem_iff_get.mp mem
 refine ⟨i,?_⟩
 rw [k]
 exact fun a => ⟨f a,⟨a,rfl⟩,(spec a).2⟩

theorem compareSize (n : Nat) (Y : Type) : Fits (Fin n) Y ∨
 ∃ m, m < n ∧ ∃ f : Fin m → Y, ∀ y, ∃ i, f i = y := by
 induction n with
 | zero => exact Or.inl ⟨Fin.elim0,fun i => Fin.elim0 i⟩
 | succ n ih =>
   rcases ih with ⟨f,inj⟩|⟨m,lt,t⟩
   · by_cases h : ∀ y, ∃ i, f i = y
     · exact Or.inr ⟨n,by omega,f,h⟩
     obtain ⟨y,hy⟩ : ∃ y, ∀ i, f i ≠ y := by
       apply Classical.byContradiction; intro no
       exact h (fun y => Classical.byContradiction fun bad => no ⟨y,fun i e => bad ⟨i,e⟩⟩)
     left
     refine ⟨fun i => if t : i.val < n then f ⟨i.val,t⟩ else y,?_⟩
     intro i j e; dsimp only at e
     split at e <;> split at e
     · exact Fin.ext (congrArg (@Fin.val n) (inj _ _ e))
     · exact False.elim (hy _ e)
     · exact False.elim (hy _ e.symm)
     exact Fin.ext (by omega)
   exact Or.inr ⟨m,by omega,t⟩
theorem minNat (R : Nat → Prop) (n : Nat) (h : R n) :
 ∃ m, R m ∧ ∀ k, R k → m ≤ k := by
 by_cases b : ∃ i, i < n ∧ R i
 · obtain ⟨i,_lt,p⟩ := b; exact minNat R i p
 exact ⟨n,h,fun k p => Nat.le_of_not_lt (fun e => b ⟨k,e,p⟩)⟩
termination_by n
theorem optimum (vs : List V) (finite : ∀ x, x ∈ vs) (v : V) (E : V → V → Prop) (q : Nat) :
 ∃ n, Optimal v q E (Fin n) := by
 obtain ⟨n,b⟩ := finiteFamily vs finite v E q
 obtain ⟨m,att,lo⟩ := minNat (fun k => ∃ H : Fin k → V → Prop, Tight v q E H) n b
 refine ⟨m,att,?_⟩
 intro Y H t
 rcases compareSize m Y with yes|⟨k,lt,f,sur⟩
 · exact yes
 exfalso
 apply Nat.not_le_of_gt lt
 apply lo
 refine ⟨fun i => H (f i),fun i => t.1 (f i),?_⟩
 intro w r
 obtain ⟨y,h⟩ := t.2 w r
 obtain ⟨i,e⟩ := sur y
 exact ⟨i,by dsimp; rw [e];exact h⟩
#print axioms optimum
-- The finite sum is represented by disjoint pairs (hole, local index).
theorem exactCost (vs : List V) (finite : ∀ x, x ∈ vs)
 (hq : 3 ≤ q) (sym : ∀ u v, E u v → E v u) (sq : SquareFree E)
 (L : V → Prop) (side : ∀ u v, E u v → (L u ↔ ¬ L v))
 (S : V → Prop) (ind : ∀ u v, E u v → S u → ¬ S v) :
 ∃ t : Subtype S → Nat, (∀ v, Optimal v.val q E (Fin (t v))) ∧
 (∃ (A : (Sigma (fun v => Fin (t v))) → V → Prop)
    (T : (Sigma (fun v => Fin (t v))) → (V → Fin q) → Prop), Represents E S A T) ∧
 (∀ (J : Type) (A : J → V → Prop) (T : J → (V → Fin q) → Prop),
   Represents E S A T → Fits (Sigma (fun v => Fin (t v))) J) := by
 let t := fun v : Subtype S => Classical.choose (optimum vs finite v.val E q)
 have opt (v : Subtype S) : Optimal v.val q E (Fin (t v)) :=
   Classical.choose_spec (optimum vs finite v.val E q)
 exact ⟨t,opt,additive hq sym sq L side ind (fun v => Fin (t v)) opt⟩
#print axioms exactCost
end FiniteCost
