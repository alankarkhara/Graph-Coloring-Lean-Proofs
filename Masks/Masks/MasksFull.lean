import Std
namespace MasksFull
open Classical
abbrev C := Option Bool
variable {V : Type}
def Proper (E : V → V → Prop) (f : V → C) :=
 ∀ u v, E u v → f u ≠ f v
def Accept (E : V → V → Prop) (m : V → Bool) :=
 ∃ f, Proper E f ∧ ∀ v, f v = none ∨ f v = some (m v)
theorem criterion (E : V → V → Prop) (m : V → Bool) :
 Accept E m ↔ ∃ S : V → Prop, (∀ u v, E u v → S u → ¬ S v) ∧
   ∀ u v, E u v → m u = m v → S u ∨ S v := by
 constructor
 · rintro ⟨f,p,h⟩
   refine ⟨fun v => f v = none, fun u v e a b => p u v e (a.trans b.symm),?_⟩
   intro u v e eq
   rcases h u with a|a
   · exact Or.inl a
   rcases h v with b|b
   · exact Or.inr b
   exact False.elim (p u v e (by rw [a,b,eq]))
 · rintro ⟨S,indep,hit⟩
   refine ⟨fun v => if S v then none else some (m v),?_,?_⟩
   · intro u v e
     by_cases a : S u
     · simp [a,indep u v e a]
     by_cases b : S v
     · simp [a,b]
     simp [a,b]; intro eq
     exact (hit u v e eq).elim a b
   · intro v; dsimp; split <;> simp
def fixBit (m : V → Bool) (f : V → C) (v : V) := (f v).getD (m v)
theorem fixed (E : V → V → Prop) (m : V → Bool) {f : V → C} (p : Proper E f) :
 Accept E (fixBit m f) := by
 refine ⟨f,p,?_⟩
 intro v; unfold fixBit; cases f v <;> simp
theorem existsMask (E : V → V → Prop) :
 (∃ m, Accept E m) ↔ ∃ f, Proper E f := by
 constructor
 · rintro ⟨m,f,p,_⟩; exact ⟨f,p⟩
 · rintro ⟨f,p⟩; exact ⟨_,fixed E (fun _ => false) p⟩

def dist (vs : List V) (m t : V → Bool) :=
 (vs.filter (fun v => m v != t v)).length
def cost (vs : List V) (m : V → Bool) (f : V → C) :=
 (vs.filter (fun v => decide (f v ≠ none ∧ f v ≠ some (m v)))).length
theorem fixedCost (vs : List V) (m : V → Bool) (f : V → C) :
 dist vs m (fixBit m f) = cost vs m f := by
 unfold dist cost
 have eq : (fun v => m v != fixBit m f v) =
     (fun v => decide (f v ≠ none ∧ f v ≠ some (m v))) := by
   funext v; unfold fixBit; cases m v <;> cases f v with
   | none => rfl
   | some a => cases a <;> rfl
 rw [eq]
theorem necessary (vs : List V) (m t : V → Bool) (f : V → C)
 (ok : ∀ v, f v = none ∨ f v = some (t v)) :
 cost vs m f ≤ dist vs m t := by
 induction vs with
 | nil => exact Nat.le_refl 0
 | cons v l ih =>
   have h := ok v
   unfold cost dist at *
   simp only [List.filter_cons]
   split <;> split <;> (try simp only [List.length_cons]) <;> try omega
   rename_i a b
   simp at a b
   exact False.elim (a.2 ((h.resolve_left a.1).trans (congrArg some b.symm)))
def Minimum (R : Nat → Prop) (r : Nat) := R r ∧ ∀ s, R s → r ≤ s
theorem least (R : Nat → Prop) (n : Nat) (h : R n) : ∃ r, Minimum R r := by
 by_cases a : ∃ i, i < n ∧ R i
 · obtain ⟨i,_hi,b⟩ := a
   exact least R i b
 exact ⟨n,h,fun s b => Nat.le_of_not_lt (fun e => a ⟨s,e,b⟩)⟩
termination_by n
def Repair (vs : List V) (E : V → V → Prop) (m : V → Bool) (r : Nat) :=
 Minimum (fun n => ∃ t, Accept E t ∧ dist vs m t = n) r
def Best (vs : List V) (E : V → V → Prop) (m : V → Bool) (r : Nat) :=
 Minimum (fun n => ∃ f, Proper E f ∧ cost vs m f = n) r
theorem same (vs : List V) (E : V → V → Prop) (m : V → Bool) (r : Nat) :
 Repair vs E m r ↔ Best vs E m r := by
 constructor
 · rintro ⟨⟨t,⟨f,p,h⟩,rfl⟩,low⟩
   exact ⟨⟨f,p,Nat.le_antisymm (necessary vs m t f h)
     (low _ ⟨_,fixed E m p,fixedCost vs m f⟩)⟩,
     by rintro _ ⟨g,q,rfl⟩; exact low _ ⟨_,fixed E m q,fixedCost vs m g⟩⟩
 · rintro ⟨⟨f,p,rfl⟩,low⟩
   exact ⟨⟨_,fixed E m p,fixedCost vs m f⟩,by
     rintro _ ⟨t,⟨g,q,h⟩,rfl⟩
     exact Nat.le_trans (low _ ⟨g,q,rfl⟩) (necessary vs m t g h)⟩
def cnt (vs : List V) (m : V → Bool) (f : V → C) (s : Bool) (a : C) :=
 (vs.filter (fun v => decide (m v = s ∧ f v = a))).length
abbrev R : C := some false
abbrev G : C := some true
abbrev B : C := none
def paint (a b x : C) : C := if x = a then R else if x = b then G else B
theorem inj : ∀ a b x y : C, a ≠ b → paint a b x = paint a b y → x = y := by
 intro a b x y ne eq
 rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> simp [paint,R,G,B] at ne eq ⊢ <;> contradiction
theorem permCost (vs : List V) (m : V → Bool) (f : V → C) (a b : C) (ne : a ≠ b) :
 cost vs m (fun v => paint a b (f v)) = cnt vs m f true a + cnt vs m f false b := by
 induction vs with
 | nil => rfl
 | cons v l ih =>
   unfold cost cnt at *
   simp only [List.filter_cons,paint] at *
   cases m v <;> by_cases ha : f v = a <;> by_cases hb : f v = b
   all_goals try exact False.elim (ne (ha.symm.trans hb))
   all_goals simp [ha,hb,ne,Ne.symm ne,R,G,B] at * <;> omega
theorem parts (vs : List V) (m : V → Bool) (f : V → C) :
 cnt vs m f true R + cnt vs m f true G + cnt vs m f true B +
 cnt vs m f false R + cnt vs m f false G + cnt vs m f false B = vs.length := by
 induction vs with
 | nil => rfl
 | cons v l ih =>
   unfold cnt at *
   simp only [List.filter_cons,List.length_cons]
   rcases e : f v with _|b
   · cases m v <;> simp [R,G,B] at * <;> omega
   cases b <;> cases m v <;> simp [R,G,B] at * <;> omega
def Balanced (vs : List V) (m : V → Bool) (f : V → C) :=
 ∀ s, cnt vs m f s R = cnt vs m f s G ∧ cnt vs m f s G = cnt vs m f s B
theorem radius (vs : List V) (E : V → V → Prop) (m : V → Bool)
 (col : ∃ f, Proper E f) :
 ∃ r, Repair vs E m r ∧ Best vs E m r ∧ r ≤ vs.length / 3 ∧
 (3*r = vs.length ↔ ∀ f, Proper E f → Balanced vs m f) := by
 obtain ⟨g,hg⟩ := col
 obtain ⟨r,h⟩ := least (fun n => ∃ f, Proper E f ∧ cost vs m f = n)
     (cost vs m g) ⟨g,hg,rfl⟩
 have all (f : V → C) (p : Proper E f) : 3*r ≤ vs.length ∧
     (3*r = vs.length → Balanced vs m f) := by
   have low (a b : C) (ne : a ≠ b) : r ≤ cnt vs m f true a + cnt vs m f false b := by
     apply h.2
     exact ⟨fun v => paint a b (f v),fun u v e eq => p u v e (inj a b _ _ ne eq),
        permCost vs m f a b ne⟩
   have u := low R G (by decide)
   have w := low R B (by decide)
   have x := low G R (by decide)
   have y := low G B (by decide)
   have z := low B R (by decide)
   have t := low B G (by decide)
   have tot := parts vs m f
   constructor
   · omega
   intro eq s; cases s <;> constructor <;> omega
 refine ⟨r,(same vs E m r).mpr h,h,by have := (all g hg).1; omega,fun e f p => (all f p).2 e,?_⟩
 intro good
 obtain ⟨f,p,c⟩ := h.1
 have tot := parts vs m f
 obtain ⟨a,b⟩ := good f p true
 obtain ⟨d,e⟩ := good f p false
 have pc := permCost vs m f R G (by decide)
 have ident : (fun v => paint R G (f v)) = f := by
   funext v; rcases f v with _|t
   · rfl
   cases t <;> rfl
 rw [ident] at pc
 omega
#print axioms criterion
#print axioms existsMask
#print axioms same
#print axioms radius
end MasksFull
