import Std
open Classical
namespace Audit
-- Pigeonhole, by moving the image of the last element to the last position.
noncomputable def swap {A : Type} (x y a : A) := if a = x then y else if a = y then x else a
theorem undo {A : Type} (x y a : A) : swap x y (swap x y a) = a := by
 unfold swap
 repeat' split
 all_goals simp_all
theorem onto (n : Nat) (f : Fin n → Fin n) (inj : ∀ i j, f i = f j → i = j) :
    ∀ a, ∃ i, f i = a := by
 induction n with
 | zero => exact fun a => Fin.elim0 a
 | succ n ih =>
   let t : Fin (n+1) := ⟨n,by omega⟩
   let g := fun i => swap (f t) t (f i)
   have gt : g t = t := by simp [g,swap]
   have gi : ∀ i j, g i = g j → i = j := by
    intro i j eq
    have e := congrArg (swap (f t) t) eq
    simp only [g,undo] at e
    exact inj _ _ e
   let up : Fin n → Fin (n+1) := fun i => ⟨i.val,by omega⟩
   have small (i : Fin n) : (g (up i)).val < n := by
    have ne : g (up i) ≠ t := by
     intro e
     have k := gi _ _ (e.trans gt.symm)
     exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val k)
    apply Classical.byContradiction; intro bad; apply ne; apply Fin.ext; change (g (up i)).val = n; omega
   let h : Fin n → Fin n := fun i => ⟨_,small i⟩
   have hi : ∀ i j, h i = h j → i = j := by
    intro i j e
    have a : g (up i) = g (up j) := Fin.ext (congrArg (@Fin.val n) e)
    exact Fin.ext (congrArg (@Fin.val (n+1)) (gi _ _ a))
   have sur : ∀ b, ∃ i, g i = b := by
    intro b
    by_cases hb : b.val < n
    · obtain ⟨i,ei⟩ := ih h hi ⟨b.val,hb⟩
      exact ⟨up i,Fin.ext (congrArg (@Fin.val n) ei)⟩
    · exact ⟨t,gt.trans (by apply Fin.ext; change n = b.val; omega)⟩
   intro a
   obtain ⟨i,k⟩ := sur (swap (f t) t a)
   have e := congrArg (swap (f t) t) k
   simp only [g,undo] at e
   exact ⟨i,e⟩
-- Paper I. Of q+1 positions colored from q colors, at least one of
-- the q tested omissions detects surjectivity.
theorem omitOne {q : Nat} (f : Fin (q+1) → Fin q)
    (full : ∀ c, ∃ i, f i = c) (skip : Fin (q+1)) :
    ∃ j, j ≠ skip ∧ ∀ c, ∃ i, i ≠ j ∧ f i = c := by
 let s := fun c => Classical.choose (full c)
 have hs : ∀ c, f (s c) = c := fun c => Classical.choose_spec (full c)
 let up : Fin q → Fin (q+1) := fun c => ⟨c.val,by omega⟩
 have missing : ∃ r, ∀ c, s c ≠ r := by
  apply Classical.byContradiction
  intro bad
  have inj : ∀ i j, up (f i) = up (f j) → i = j := by
   have sec (i : Fin (q+1)) : s (f i) = i := by
    apply Classical.byContradiction
    intro ne
    apply bad; refine ⟨i,?_⟩
    intro c e
    have a := hs c
    rw [e] at a
    exact ne ((congrArg s a).trans e)
   intro i j eq
   have k : f i = f j := Fin.ext (congrArg (@Fin.val (q+1)) eq)
   exact (sec i).symm.trans ((congrArg s k).trans (sec j))
  obtain ⟨i,k⟩ := onto _ (fun i => up (f i)) inj ⟨q,by omega⟩
  exact (Nat.ne_of_lt (f i).isLt) (congrArg Fin.val k)
 obtain ⟨r,hr⟩ := missing
 by_cases a : r = skip
 · subst skip
   refine ⟨s (f r),hr _,?_⟩
   intro c
   by_cases e : c = f r
   · exact ⟨r,Ne.symm (hr _),e.symm⟩
   · refine ⟨s c,?_,hs _⟩
     intro b
     exact e ((hs c).symm.trans ((congrArg f b).trans (hs _)))
 · exact ⟨r,a,fun c => ⟨s c,hr c,hs _⟩⟩
-- Paper II. A minimal cover by singleton-or-empty exclusions pairs
-- the branches bijectively with the colors in the vertex list.
theorem essential {I A : Type} (blocks : I → A → Prop)
    (single : ∀ i a b, blocks i a → blocks i b → a = b)
    (cover : ∀ a, ∃ i, blocks i a)
    (privateColor : ∀ i, ∃ a, blocks i a ∧ ∀ j, blocks j a → j = i) :
    ∃ h : I → A, (∀ i, blocks i (h i)) ∧
      (∀ i j, h i = h j → i = j) ∧ (∀ a, ∃ i, h i = a) := by
 let h := fun i => Classical.choose (privateColor i)
 have spec (i) : blocks i (h i) ∧ ∀ j, blocks j (h i) → j = i :=
  Classical.choose_spec (privateColor i)
 refine ⟨h,fun i => (spec i).1,?_,?_⟩
 · intro i j eq
   exact (spec j).2 i (eq ▸ (spec i).1)
 · intro a
   obtain ⟨i,k⟩ := cover a
   exact ⟨i,single _ _ _ (spec i).1 k⟩
#print axioms omitOne
#print axioms essential
end Audit
namespace Audit
-- Partition masks with a common pool of q-2 remaining colors.
def member {q : Nat} {V : Type} (p : V → Fin q) (m : V → Prop) :=
 ∃ i j : Fin q, i ≠ j ∧ (∀ x, p x = i → m x) ∧ (∀ x, p x = j → ¬m x)
theorem rigidity {q : Nat} (hq : 2 ≤ q) {V : Type} (p r : V → Fin q)
    (hp : ∀ i, ∃ x, p x = i)
    (sub : ∀ m, member r m → member p m) :
    ∀ x y, r x = r y ↔ p x = p y := by
 have h : ∀ i, ∃ j, ∀ x, p x = j → r x = i := by
   intro i
   have diff : ∃ k : Fin q, i ≠ k := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1,by omega⟩,fun e => by have k : i.val = 1 := congrArg Fin.val e; omega⟩
    · exact ⟨⟨0,by omega⟩,fun e => h0 (congrArg Fin.val e)⟩
   obtain ⟨k,ne⟩ := diff
   obtain ⟨j,_,_,hj,_⟩ := sub (fun x => r x = i)
     ⟨i,k,ne,fun _ e => e,fun x a b => ne (b.symm.trans a)⟩
   exact ⟨j,hj⟩
 let f := fun i => Classical.choose (h i)
 have t : ∀ i x, p x = f i → r x = i := fun i => Classical.choose_spec (h i)
 have inj : ∀ i j, f i = f j → i = j := by
   intro i j eq
   obtain ⟨x,hx⟩ := hp (f i)
   exact (t i x hx).symm.trans (t j x (hx.trans eq))
 have e : ∀ x, p x = f (r x) := by
   intro x
   obtain ⟨i,hi⟩ := onto q f inj (p x)
   rw [t i x hi.symm]; exact hi.symm
 intro x y
 rw [e x,e y]
 exact ⟨fun hxy => congrArg f hxy,inj _ _⟩
-- After subtracting constants, the coefficient of the variable sum of powers is positive.
theorem improve (A B P Q : Nat) (hx : B < A) (hp : Q < P) :
    2*(P-Q)*(A+2*B) < 2*(P-Q)*(2*A+B) := by
 exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
#print axioms rigidity
#print axioms improve
end Audit
