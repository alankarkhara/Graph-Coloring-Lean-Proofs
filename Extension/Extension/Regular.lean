import Locality
namespace Regular
open Classical Partial Locality
variable {V : Type} {q : Nat} {E : V → V → Prop} {v : V}
-- Label a neighborhood by one extra vertex and one vertex per color.
structure Frame (E : V → V → Prop) (v : V) (q : Nat) where
 pick : Option (Fin q) → V
 name : V → Option (Fin q)
 edge : ∀ a, E v (pick a)
 left : ∀ a, name (pick a) = a
 right : ∀ x, E v x → pick (name x) = x
abbrev C (q : Nat) := Option (Fin q)
def merge (i : Fin q) (a : C q) := a.getD i
theorem distinct (i : Fin q) (a b : C q) (x : a ≠ some i) (y : b ≠ some i)
 (h : merge i a = merge i b) : a = b := by
 cases a <;> cases b <;> simp [merge] at * <;> simp_all
theorem which (f : C q → Fin q) (full : ∀ a, ∃ x, f x = a) :
 ∃ i, ∀ a, ∃ x, x ≠ some i ∧ f x = a := by
 by_cases h : ∀ a, ∃ i, f (some i) = a
 · obtain ⟨i,e⟩ := h (f none)
   refine ⟨i,?_⟩
   intro a
   obtain ⟨j,k⟩ := h a
   by_cases m : j = i
   · subst j; exact ⟨none,by simp,e.symm.trans k⟩
   exact ⟨some j,by simp [m],k⟩
 let g := fun a => Classical.choose (full a)
 have spec (a) : f (g a) = a := Classical.choose_spec (full a)
 by_cases no : ∃ i, ∀ a, g a ≠ some i
 · obtain ⟨i,p⟩ := no; exact ⟨i,fun a => ⟨g a,p a,spec a⟩⟩
 have sec (i) : g (f (some i)) = some i := by
   apply Classical.byContradiction; intro n; apply no
   exact ⟨i,fun a e => n (by rw [← e,spec])⟩
 exact False.elim (h (Audit.onto q (fun i => f (some i)) (by
   intro i j e; exact Option.some.inj ((sec i).symm.trans ((congrArg g e).trans (sec j))))))
theorem omitted {A : V → Prop} (p : Frame E v q)
 (sm : ∃ idx : V → Fin q, Small A idx) : ∃ a, ¬ A (p.pick a) := by
 obtain ⟨idx,size⟩ := sm
 apply Classical.byContradiction; intro h
 have all (a) : A (p.pick a) := Classical.byContradiction (fun n => h ⟨a,n⟩)
 have inj (a b) (eq : idx (p.pick a) = idx (p.pick b)) : a = b := by
   have t := congrArg p.name (size.inj _ _ (all a) (all b) eq)
   simpa [p.left] using t
 obtain ⟨i,e⟩ := Audit.onto q (fun i => idx (p.pick (some i)))
   (fun i j k => Option.some.inj (inj (some i) (some j) k)) (idx (p.pick none))
 exact Option.noConfusion (inj (some i) none e)
theorem localCost (p : Frame E v q) : Optimal v q E (Fin q) := by
 constructor
 · let A := fun i x => E v x ∧ p.name x ≠ some i
   refine ⟨A,?_,?_⟩
   · intro i
     refine ⟨fun x h => h.1,⟨fun x => merge i (p.name x),?_⟩,fun x => merge i (p.name x),?_⟩
     · constructor
       intro x y hx hy eq
       have k := distinct i _ _ hx.2 hy.2 eq
       exact (p.right x hx.1).symm.trans ((congrArg p.pick k).trans (p.right y hy.1))
     intro a
     by_cases e : a = i
     · subst a; exact ⟨p.pick none,⟨p.edge _,by simp [p.left]⟩,by simp [p.left,merge]⟩
     exact ⟨p.pick (some a),⟨p.edge _,by simp [p.left,e]⟩,by simp [p.left,merge]⟩
   intro w full
   obtain ⟨i,h⟩ := which (fun a => w (p.pick a)) (by
     intro a; obtain ⟨x,e,t⟩ := full a; exact ⟨p.name x,by dsimp; rw [p.right x e,t]⟩)
   refine ⟨i,?_⟩
   intro a; obtain ⟨b,ne,t⟩ := h a
   exact ⟨p.pick b,⟨p.edge b,by rw [p.left];exact ne⟩,t⟩
 intro Y A h
 let miss := fun i => Classical.choose (omitted p (h.1 i).2.1)
 have no (i) : ¬ A i (p.pick (miss i)) := Classical.choose_spec (omitted p (h.1 i).2.1)
 have hit (a b : C q) (ne : a ≠ b) : ∃ i, miss i = a ∨ miss i = b := by
   let swap := fun x : C q => if x = a then none else if x = none then a else x
   have inv (x) : swap (swap x) = x := by
     dsimp only [swap]; repeat' split
     all_goals simp_all
   have sa : swap a = none := by simp [swap]
   obtain ⟨k,sk⟩ : ∃ k, swap b = some k := by
     cases e : swap b with
     | none => exact False.elim (ne (by rw [← inv a,← inv b,sa,e]))
     | some k => exact ⟨k,rfl⟩
   let w := fun x => merge k (swap (p.name x))
   obtain ⟨i,r⟩ := h.2 w (by
     intro c; exact ⟨p.pick (swap (some c)),p.edge _,by simp [w,p.left,inv,merge]⟩)
   refine ⟨i,?_⟩
   apply Classical.byContradiction; intro n
   have m : swap (miss i) ≠ some k := by
     intro e; exact n (Or.inr (by rw [← inv (miss i),← inv b,e,sk]))
   have l : swap (miss i) ≠ none := by
     intro e; exact n (Or.inl (by rw [← inv (miss i),← inv a,e,sa]))
   obtain ⟨x,hx,eq⟩ := r (merge k (swap (miss i)))
   have kn : merge k (swap (miss i)) ≠ k := by
     cases e : swap (miss i) <;> simp [e,merge] at *
     assumption
   have o : swap (p.name x) ≠ some k := by
     intro e; apply kn; rw [← eq];simp [w,e,merge]
   have eq' := distinct k _ _ o m eq
   have ex : p.name x = miss i := by simpa [inv] using congrArg swap eq'
   exact no i (by rw [← ex,p.right x ((h.1 i).1 _ hx)];exact hx)
 have build (f : Fin q → C q) (inj : ∀ i j, f i = f j → i = j)
     (all : ∀ i, ∃ y, miss y = f i) : Fits (Fin q) Y := by
   refine ⟨fun i => Classical.choose (all i),?_⟩
   intro i j e
   exact inj i j ((Classical.choose_spec (all i)).symm.trans ((congrArg miss e).trans (Classical.choose_spec (all j))))
 by_cases all : ∀ i, ∃ y, miss y = some i
 · exact build some (fun _ _ => Option.some.inj) all
 obtain ⟨k,n⟩ : ∃ k, ¬ ∃ y, miss y = some k := by
   apply Classical.byContradiction; intro bad
   exact all (fun i => Classical.byContradiction fun no => bad ⟨i,no⟩)
 let f := fun i => if i = k then none else some i
 apply build f
 · intro i j; dsimp only [f]; split <;> split <;> simp_all
 intro i
 have ne : f i ≠ some k := by dsimp only [f]; split <;> simp_all
 obtain ⟨y,t⟩ := hit (f i) (some k) ne
 exact ⟨y,t.resolve_right (fun e => n ⟨y,e⟩)⟩
#print axioms localCost
theorem scope (hq : 3 ≤ q) (sym : ∀ u v, E u v → E v u) (sq : SquareFree E)
 (L : V → Prop) (side : ∀ u v, E u v → (L u ↔ ¬ L v))
 (S : V → Prop) (ind : ∀ u v, E u v → S u → ¬ S v)
 (frames : ∀ v : Subtype S, Frame E v.val q) :
 (∃ (A : (Sigma (fun _ : Subtype S => Fin q)) → V → Prop)
    (T : (Sigma (fun _ : Subtype S => Fin q)) → (V → Fin q) → Prop), Represents E S A T) ∧
 (∀ (J : Type) (A : J → V → Prop) (T : J → (V → Fin q) → Prop),
   Represents E S A T → Fits (Sigma (fun _ : Subtype S => Fin q)) J) :=
 additive hq sym sq L side ind (fun _ => Fin q) (fun x => localCost (frames x))
#print axioms scope
end Regular
