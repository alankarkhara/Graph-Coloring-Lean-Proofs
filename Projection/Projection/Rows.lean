import Audit
open Classical
namespace Rows
variable {d : Nat}
abbrev C (d : Nat) := Fin (d+1)
abbrev End (d : Nat) := C d → C d
abbrev Mid (d : Nat) := Fin d → C d
def free {P : Type} (w : P → C d) (a : C d) := ∀ i, w i ≠ a
def skip (a : C d) (i : Fin d) : C d :=
 if i.val < a.val then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩
theorem diff (a : C d) (i : Fin d) : skip a i ≠ a := by
 unfold skip; split <;> intro e <;> have := congrArg Fin.val e <;> simp at this <;> omega
theorem inj (a : C d) (i j : Fin d) (e : skip a i = skip a j) : i = j := by
 unfold skip at e
 split at e <;> split at e <;> have := congrArg Fin.val e <;> simp at this <;> apply Fin.ext <;> omega
theorem reach {a x : C d} (h : x ≠ a) : ∃ i, skip a i = x := by
 have ne : x.val ≠ a.val := fun e => h (Fin.ext e)
 by_cases b : x.val < a.val
 · exact ⟨⟨x.val,by omega⟩,by simp [skip,b]⟩
 refine ⟨⟨x.val-1,by omega⟩,?_⟩
 unfold skip; split <;> apply Fin.ext <;> simp_all <;> omega
noncomputable def last (hd : 2 ≤ d) (a : C d) : End d :=
 fun x => if x = a then skip a ⟨0,by omega⟩ else x
theorem lastFree (hd : 2 ≤ d) (a x : C d) : free (last hd a) x ↔ x = a := by
 constructor
 · intro h; exact Classical.byContradiction fun e => h x (by simp [last,e])
 rintro rfl i
 unfold last; split
 · exact diff _ _
 assumption
theorem spare (hd : 2 ≤ d) (a b : C d) : ∃ i : Fin d, skip a i ≠ b := by
   by_cases e : skip a ⟨0,by omega⟩ = b
   · exact ⟨⟨1,by omega⟩,fun k => by
       have := inj a _ _ (k.trans e.symm); have := congrArg Fin.val this; contradiction⟩
   exact ⟨_,e⟩
noncomputable def middle (hd : 2 ≤ d) (a b : C d) : Mid d :=
 let j := Classical.choose (spare hd a b)
 fun i => if skip a i = b then skip a j else skip a i
theorem midFree (hd : 2 ≤ d) (a b x : C d) :
 free (middle hd a b) x ↔ x = a ∨ x = b := by
 constructor
 · intro h; by_cases e : x = a
   · exact Or.inl e
   obtain ⟨i,hi⟩ := reach e
   right; apply Classical.byContradiction; intro n
   exact h i (by simp [middle,hi,n])
 rintro (rfl|rfl) i
 · unfold middle; split <;> exact diff _ _
 unfold middle; split
 · exact Classical.choose_spec (spare hd a x)
 assumption

structure Tail (d : Nat) where
 ms : List (Mid d)
 final : End d
def run (z : End d) : List (Mid d) → C d → Prop
 | [],x => ∃ y, y ≠ x ∧ free z y
 | w::ws,x => ∃ y, y ≠ x ∧ free w y ∧ run z ws y
abbrev play (t : Tail d) := run t.final t.ms
def accepts (l : End d) (t : Tail d) := ∃ a, free l a ∧ play t a
def prepend (b : Mid d) (t : Tail d) : Tail d := ⟨b::t.ms,t.final⟩
inductive Mix : Tail d → Tail d → Tail d → Prop
 | right (t u : Tail d) : Mix t u u
 | more {t u v : Tail d} (b c : Mid d) : Mix t u v →
    Mix (prepend b t) (prepend c u) (prepend b v)
-- Existence of a family of suffixes blocking precisely a given incoming
-- color. Two different members have a successful splice.
def Family (n : Nat) (a : C d) (T : Fin (d^n) → Tail d) :=
 (∀ i, (T i).ms.length = n) ∧
 (∀ i x, play (T i) x ↔ x ≠ a) ∧
 ∀ i j, i ≠ j → ∃ t, Mix (T i) (T j) t ∧ play t a
def digit {b : Nat} (h : 0 < b) {m : Nat} (i : Fin (m*b)) : Fin b :=
 ⟨i.val % b,Nat.mod_lt _ h⟩
def rest {b : Nat} (h : 0 < b) {m : Nat} (i : Fin (m*b)) : Fin m :=
 ⟨i.val / b,(Nat.div_lt_iff_lt_mul h).mpr i.isLt⟩
theorem code {b m : Nat} (h : 0 < b) (i j : Fin (m*b))
 (x : digit h i = digit h j) (y : rest h i = rest h j) : i = j := by
 have a := congrArg Fin.val x; have c := congrArg Fin.val y
 dsimp only [digit,rest] at a c
 apply Fin.ext
 exact (Nat.div_add_mod i.val b).symm.trans (by rw [a,c,Nat.div_add_mod])
theorem family (hd : 2 ≤ d) (n : Nat) (a : C d) : ∃ T, Family n a T := by
 induction n generalizing a with
 | zero =>
   refine ⟨fun _ => ⟨[],last hd a⟩,fun _ => rfl,?_,?_⟩
   · intro _ x; simp [play,run,lastFree,ne_comm]
   intro i j h; exact False.elim (h (Fin.ext (by simp at *;omega)))
 | succ n ih =>
   let U := fun b => Classical.choose (ih b)
   have spec (b) : Family n b (U b) := Classical.choose_spec (ih b)
   have pos : 0 < d := by omega
   unfold Family
   rw [Nat.pow_succ]
   let label := fun i : Fin (d^n*d) => skip a (digit pos i)
   let w := fun i => middle hd a (label i)
   let t := fun i => U (label i) (rest pos i)
   refine ⟨fun i => prepend (w i) (t i),?_,?_,?_⟩
   · intro i; exact congrArg Nat.succ ((spec _).1 _)
   · intro i x
     change (∃ y, y ≠ x ∧ free (w i) y ∧ play (t i) y) ↔ _
     constructor
     · rintro ⟨y,ne,f,p⟩
       have e := ((midFree hd a (label i) y).mp f).resolve_right (((spec _).2.1 _ _).mp p)
       exact e ▸ Ne.symm ne
     intro h
     exact ⟨a,Ne.symm h,(midFree _ _ _ _).mpr (.inl rfl),
       ((spec _).2.1 _ _).mpr (Ne.symm (diff _ _))⟩
   intro i j ne
   have extend (s : Tail d) (mix : Mix (t i) (t j) s) (ok : play s (label i)) :
     ∃ u, Mix (prepend (w i) (t i)) (prepend (w j) (t j)) u ∧ play u a :=
     ⟨_,.more _ _ mix,label i,diff _ _,(midFree _ _ _ _).mpr (.inr rfl),ok⟩
   by_cases e : label i = label j
   · have r : rest pos i ≠ rest pos j := fun k => ne (code pos i j (inj a _ _ e) k)
     obtain ⟨s,h,p⟩ := (spec (label i)).2.2 _ _ r
     apply extend s _ p
     dsimp only [t]; rw [← e]; exact h
   exact extend (t j) (.right _ _) (((spec _).2.1 _ _).mpr e)
theorem mixlen {t u s : Tail d} (m : Mix t u s) : s.ms.length = u.ms.length := by
 induction m with
 | right => rfl
 | more _ _ _ ih => exact congrArg Nat.succ ih
-- A row may specify any subset of the ports. Matching the row is a
-- product of predicates on the endpoint and internal blocks.
def blocks : List (Mid d → Prop) → List (Mid d) → Prop
 | [],[] => True
 | h::hs,b::bs => h b ∧ blocks hs bs
 | _,_ => False
def matchesRow (l : End d → Prop) (p : List (Mid d → Prop)) (r : End d → Prop)
 (x : End d) (t : Tail d) :=
 l x ∧ blocks p t.ms ∧ r t.final
theorem closed {t u s : Tail d} (m : Mix t u s) (p : List (Mid d → Prop)) (r : End d → Prop)
 (a : blocks p t.ms) (b : blocks p u.ms) (z : r u.final) : blocks p s.ms ∧ r s.final := by
 induction m generalizing p with
 | right => exact ⟨b,z⟩
 | more _ _ _ ih =>
   cases p with
   | nil => exact False.elim a
   | cons h hs =>
     simp only [prepend,blocks] at *
     obtain ⟨v,w⟩ := ih hs a.2 b.2 z
     exact ⟨⟨a.1,v⟩,w⟩
theorem lower (hd : 2 ≤ d) (n : Nat) {I : Type}
 (l : I → End d → Prop) (p : I → List (Mid d → Prop)) (r : I → End d → Prop)
 (desc : ∀ x t, t.ms.length = n → (¬ accepts x t ↔ ∃ i, matchesRow (l i) (p i) (r i) x t)) :
 ∃ pick : Fin ((d+1)*d^n) → I, ∀ i j, pick i = pick j → i = j := by
 let U := fun a => Classical.choose (family hd n a)
 have spec (a) : Family n a (U a) := Classical.choose_spec (family hd n a)
 have pos := Nat.pow_pos (n:=n) (show 0 < d by omega)
 let c := fun i : Fin ((d+1)*d^n) => rest pos i
 let x := fun i => last hd (c i)
 let t := fun i => U (c i) (digit pos i)
 have len (i) : (t i).ms.length = n := (spec _).1 _
 have reject (i) : ¬ accepts (x i) (t i) := by
   rintro ⟨a,f,h⟩
   exact ((spec _).2.1 _ _).mp h ((lastFree _ _ _).mp f)
 have rows (i) := (desc _ _ (len i)).mp (reject i)
 let pick := fun i => Classical.choose (rows i)
 have ok (i) : matchesRow (l (pick i)) (p (pick i)) (r (pick i)) (x i) (t i) :=
   Classical.choose_spec (rows i)
 refine ⟨pick,?_⟩
 intro i j eq
 have a := ok i
 have b := ok j
 rw [← eq] at b
 have no (s) (m : Mix (t i) (t j) s) : ¬ play s (c i) := by
   intro good
   apply (desc (x i) s ((mixlen m).trans (len j))).mpr
     ⟨pick i,a.1,closed m _ _ a.2.1 b.2.1 b.2.2⟩
   exact ⟨c i,(lastFree hd _ _).mpr rfl,good⟩
 have same : c i = c j := Classical.byContradiction fun h =>
   no _ (.right _ _) (((spec _).2.1 _ _).mpr h)
 apply code pos i j _ same
 apply Classical.byContradiction
 intro ne
 obtain ⟨s,h,k⟩ := (spec (c i)).2.2 _ _ ne
 apply no s _ k
 dsimp only [t]; rw [← same]; exact h
#print axioms lower
end Rows
