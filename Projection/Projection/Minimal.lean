import Branch
namespace Minimal
open Classical
variable {V C : Type}
-- Paths avoiding a specified vertex.
inductive Away (E : V → V → Prop) (r x : V) : V → Prop where
 | start : x ≠ r → Away E r x x
 | step {y z} : Away E r x y → E y z → z ≠ r → Away E r x z
variable {E : V → V → Prop} {r x : V}
theorem transfer (sym : ∀ a b, E a b → E b a)
 {y z} (p : Away E r x y) (t : Away E r z y) : Away E r z x := by
 induction p with
 | start => exact t
 | @step a b h e _ ih =>
   have ne : a ≠ r := by cases h <;> assumption
   exact ih (.step t (sym a b e) ne)
def Forest (E : V → V → Prop) :=
 ∀ r a b, E r a → E r b → Away E r a b → a = b
def Colors (E : V → V → Prop) (L : V → C → Prop) (S : V → Prop) (g : V → C) :=
 (∀ u, S u → L u (g u)) ∧ ∀ u v, S u → S v → E u v → g u ≠ g v
theorem forcedDegree (sym : ∀ u v, E u v → E v u) (loop : ∀ u, ¬ E u u)
 (tree : Forest E) (L : V → C → Prop)
 (bad : ¬ ∃ g, Colors E L (fun _ => True) g)
 (del : ∀ x, ∃ g, Colors E L (fun v => v ≠ x) g) (r : V) :
 ∃ f : Subtype (E r) → Subtype (L r),
   (∀ i j, f i = f j → i = j) ∧ (∀ a, ∃ i, f i = a) ∧
   ∀ (i : Subtype (E r)) (g : V → C), Colors E L (fun v => v ≠ r) g →
     g i.val = (f i).val := by
 let I := Subtype (E r)
 let S := fun (i : I) v => Away E r i.val v
 let O := fun (i : I) a => ∃ g, Colors E L (S i) g ∧ g i.val = a
 have near (i : I) : S i i.val := .start (fun e => loop r (Eq.mp (congrArg (E r) e) i.property))
 have different (i : I) (v) (h : S i v) : v ≠ r := by cases h <;> assumption
 have disjoint (i j : I) (v) (a : S i v) (b : S j v) : i = j :=
   Subtype.ext (tree r _ _ i.property j.property (transfer sym b a))
 obtain ⟨base,hb⟩ := del r
 have live (i : I) : ∃ a, O i a := by
   exact ⟨base i.val,base,⟨fun u h => hb.1 u (different i u h),
     fun u v p q => hb.2 u v (different i u p) (different i v q)⟩,rfl⟩
 have minimal (i : I) : Branch.viable (L r) O (fun j => j ≠ i) := by
   obtain ⟨g,hg⟩ := del i.val
   have ri : r ≠ i.val := fun e => different i _ (near i) e.symm
   refine ⟨g r,hg.1 r ri,?_⟩
   intro j ne
   have out (v) (p : S j v) : v ≠ i.val := by
     intro h; subst v; exact ne (disjoint j i _ p (near i))
   exact ⟨g j.val,⟨g,⟨fun u p => hg.1 u (out u p),
     fun u v p q => hg.2 u v (out u p) (out v q)⟩,rfl⟩,
     Ne.symm (hg.2 _ _ ri (out _ (near j)) j.property)⟩
 have blocked : ¬ Branch.viable (L r) O (fun _ => True) := by
   rintro ⟨a,la,h⟩
   have wit (i : I) : ∃ g, Colors E L (S i) g ∧ g i.val ≠ a := by
     obtain ⟨b,⟨g,p,e⟩,n⟩ := h i trivial
     exact ⟨g,p,e ▸ n⟩
   let g := fun i => Classical.choose (wit i)
   have spec (i) : Colors E L (S i) (g i) ∧ g i i.val ≠ a := Classical.choose_spec (wit i)
   let f := fun v => if v = r then a else
     if hh : ∃ i, S i v then g (Classical.choose hh) v else base v
   have hit (i : I) (v) (p : S i v) : f v = g i v := by
     have ex : ∃ j, S j v := ⟨i,p⟩
     dsimp only [f]
     rw [if_neg (different i v p),dif_pos ex,disjoint _ i v (Classical.choose_spec ex) p]
   have miss (v) (nr : v ≠ r) (no : ¬ ∃ i, S i v) : f v = base v := by simp [f,nr,no]
   have root (v) (e : E r v) : f v ≠ f r := by
     let i : I := ⟨v,e⟩
     rw [hit i v (near i),show f r = a by simp [f]]
     exact (spec i).2
   apply bad
   refine ⟨f,?_,?_⟩
   · intro u _
     by_cases ur : u = r
     · subst u; simpa [f] using la
     by_cases ex : ∃ i, S i u
     · obtain ⟨i,p⟩ := ex; rw [hit i u p]; exact (spec i).1.1 u p
     rw [miss u ur ex]; exact hb.1 u ur
   intro u v _ _ e
   by_cases ur : u = r
   · subst u; exact Ne.symm (root v e)
   by_cases vr : v = r
   · subst v; exact root u (sym u r e)
   by_cases ex : ∃ i, S i u
   · obtain ⟨i,p⟩ := ex
     have q : S i v := .step p e vr
     rw [hit i u p,hit i v q]; exact (spec i).1.2 u v p q e
   have no : ¬ ∃ i, S i v := by
     rintro ⟨i,q⟩; exact ex ⟨i,.step q (sym u v e) ur⟩
   rw [miss u ur ex,miss v vr no]; exact hb.2 _ _ ur vr e
 obtain ⟨f,force,inj,onto⟩ := Branch.listDegree (L r) O live blocked minimal
 refine ⟨f,inj,onto,?_⟩
 intro i g h
 exact force i (g i.val) ⟨g,⟨fun u q => h.1 u (different i u q),
   fun u v q z => h.2 u v (different i u q) (different i v z)⟩,rfl⟩
#print axioms forcedDegree
theorem degree (sym : ∀ u v, E u v → E v u) (loop : ∀ u, ¬ E u u)
 (tree : Forest E) (L : V → C → Prop)
 (bad : ¬ ∃ g, Colors E L (fun _ => True) g)
 (del : ∀ x, ∃ g, Colors E L (fun v => v ≠ x) g) (r : V) :
 ∃ f : Subtype (E r) → Subtype (L r),
   (∀ i j, f i = f j → i = j) ∧ (∀ a, ∃ i, f i = a) := by
 obtain ⟨f,a,b,_⟩ := forcedDegree sym loop tree L bad del r
 exact ⟨f,a,b⟩
#print axioms degree
end Minimal
