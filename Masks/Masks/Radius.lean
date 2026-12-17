import Count
import Gap
namespace Radius
open Count Classical
variable {V A : Type} [DecidableEq A]
def size (l : List V) (p : V → A) (a : A) := (l.filter (fun v => decide (p v = a))).length
def ones (l : List V) (p : V → A) (a : A) (m : Mask V) :=
 (l.filter (fun v => decide (p v = a) && m v)).length
def pay (l : List V) (p : V → A) (m : Mask V) (a b : A) :=
 ones l p a m + (size l p b - ones l p b m)
def can (l : List V) (p : V → A) (m : Mask V) (r : Nat) :=
 ∃ a b, a ≠ b ∧ pay l p m a b ≤ r
def fixed (l : List V) (p : V → A) (r : Nat) := ∀ m, can l p m r
theorem le (l : List V) (p : V → A) (a : A) (m : Mask V) : ones l p a m ≤ size l p a := by
 induction l with
 | nil => exact Nat.le_refl 0
 | cons x l ih =>
   unfold ones size at *
   by_cases h : p x = a <;> cases g : m x <;> simp [List.filter_cons,h,g] <;> omega
theorem evenMask (l : List V) (nd : l.Nodup) (p : V → A) :
 ∃ m, ∀ a, ones l p a m = size l p a / 2 := by
 induction l with
 | nil => exact ⟨fun _ => false,fun _ => by simp [size,ones]⟩
 | cons x l ih =>
   obtain ⟨nx,d⟩ := List.nodup_cons.mp nd
   obtain ⟨m,h⟩ := ih d
   let c := decide (size l p (p x) % 2 = 1)
   let w := put m x c
   refine ⟨w,?_⟩
   intro a
   have eq : ones l p a w = ones l p a m := by
     unfold ones;congr 1
     have aux (xs : List V) (n : x ∉ xs) :
         xs.filter (fun v => decide (p v = a) && w v) =
         xs.filter (fun v => decide (p v = a) && m v) := by
       induction xs with
       | nil => rfl
       | cons y ys ih =>
         simp at n
         have t : w y = m y := by simp [w,put,Ne.symm n.1]
         simp only [List.filter_cons,t,ih n.2]
     exact aux l nx
   have wx : w x = c := by simp [w,put]
   rw [h] at eq
   unfold ones size at eq ⊢
   by_cases t : p x = a
   · subst a
     by_cases e : size l p (p x) % 2 = 1
     · have w1 : w x = true := by simp [wx,c,e]
       unfold size at e; simp [List.filter_cons,w1];omega
     have w0 : w x = false := by simp [wx,c,e]
     unfold size at e; simp [List.filter_cons,w0];omega
   simp [List.filter_cons,t,eq]
theorem criterion (l : List V) (nd : l.Nodup) (p : V → A) (r : Nat) :
 fixed l p r ↔ ∃ a b, a ≠ b ∧ (size l p a + size l p b)/2 ≤ r := by
 constructor
 · intro all
   obtain ⟨m,h⟩ := evenMask l nd p
   obtain ⟨a,b,ne,c⟩ := all m
   unfold pay at c; rw [h,h] at c
   exact ⟨a,b,ne,Nat.le_trans (Gap.balanced _ _) c⟩
 rintro ⟨a,b,ne,k⟩ m
 have h := Gap.pairBound _ _ _ _ (le l p a m) (le l p b m)
 by_cases t : pay l p m a b ≤ r
 · exact ⟨a,b,ne,t⟩
 exact ⟨b,a,ne.symm,by unfold pay at *;omega⟩
theorem radius (l : List V) (nd : l.Nodup) (p : V → A) (a b : A) (ne : a ≠ b)
 (lo : ∀ x y, x ≠ y → size l p a + size l p b ≤ size l p x + size l p y) :
 MasksFull.Minimum (fixed l p) ((size l p a+size l p b)/2) := by
 refine ⟨(criterion l nd p _).mpr ⟨a,b,ne,Nat.le_refl _⟩,?_⟩
 intro r f
 obtain ⟨x,y,d,h⟩ := (criterion l nd p r).mp f
 have := lo x y d;omega
-- pay is the exact Hamming distance to the subcube for an ordered pair
def fix (p : V → A) (m : Mask V) (a b : A) (x : V) :=
 if p x = a then false else if p x = b then true else m x
def ok (p : V → A) (w : Mask V) (a b : A) :=
 (∀ x, p x = a → w x = false) ∧ ∀ x, p x = b → w x = true
theorem fee (l : List V) (p : V → A) (m : Mask V) (a b : A) (ne : a ≠ b) :
 MasksFull.Minimum (fun d => ∃ w, ok p w a b ∧ MasksFull.dist l m w = d) (pay l p m a b) := by
 have law (xs : List V) (w : Mask V) (h : ok p w a b) :
    pay xs p m a b ≤ MasksFull.dist xs m w ∧
    (w = fix p m a b → pay xs p m a b = MasksFull.dist xs m w) := by
   induction xs with
   | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
   | cons x xs ih =>
     have k := le xs p b m
     have add : pay (x::xs) p m a b = pay xs p m a b +
        (if m x != fix p m a b x then 1 else 0) := by
       unfold pay size ones at *
       by_cases e : p x = a <;> by_cases t : p x = b <;> cases g : m x
       all_goals try exact False.elim (ne (e.symm.trans t))
       all_goals simp [List.filter_cons,e,t,fix,g,ne,Ne.symm ne] <;> omega
     have sub : MasksFull.dist (x::xs) m w = MasksFull.dist xs m w +
         (if m x != w x then 1 else 0) := by
       unfold MasksFull.dist; simp only [List.filter_cons];split <;> simp
     rw [add,sub]
     constructor
     · apply Nat.add_le_add ih.1
       unfold fix; split
       · rw [h.1 x (by assumption)]; exact Nat.le_refl _
       split
       · rw [h.2 x (by assumption)]; exact Nat.le_refl _
       simp
     intro e;rw [ih.2 e,e]
 let w := fix p m a b
 have hw : ok p w a b := ⟨fun x e => by simp [w,fix,e],fun x e => by simp [w,fix,e,Ne.symm ne]⟩
 exact ⟨⟨w,hw,((law l w hw).2 rfl).symm⟩,by rintro _ ⟨t,h,rfl⟩;exact (law l t h).1⟩
def adaptive (l : List V) (E : V → V → Prop) (r : Nat) :=
 ∀ m, ∃ p : V → Col, proper E p ∧ can l p m r
def commit (l : List V) (E : V → V → Prop) (r : Nat) :=
 ∃ p : V → Col, proper E p ∧ fixed l p r
theorem zeroBit (l : List V) (p : V → Col) (a b : Col) :
 pay l p (fun _ => false) a b = size l p b := by
 have h (i : Col) : ones l p i (fun _ => false) = 0 := by
   unfold ones; simp
 unfold pay;rw [h,h];omega
theorem positive (l : List V) (full : ∀ x, x ∈ l) (p : V → Col) (sur : ∀ a, ∃ v, p v = a)
 (i : Col) : 0 < size l p i := by
 obtain ⟨v,h⟩ := sur i
 have mem : v ∈ l.filter (fun x => decide (p x = i)) := List.mem_filter.mpr ⟨full v,by simp [h]⟩
 unfold size
 cases e : l.filter (fun x => decide (p x = i)) with
 | nil => rw [e] at mem; simp at mem
 | cons => simp
theorem allSizes (l : List V) (p : V → Col) : size l p 0 + size l p 1 + size l p 2 = l.length := by
 induction l with
 | nil => rfl
 | cons y ys z =>
   unfold size at *
   rcases cover 0 1 2 (p y) (by unfold D;decide) with e|e|e <;> simp [List.filter_cons,e] <;> omega
theorem small (l : List V) (nd : l.Nodup) (full : ∀ x, x ∈ l) (E : V → V → Prop)
 (chi : ∀ p, proper E p → ∀ i, ∃ x, p x = i) (short : l.length ≤ 6)
 (r : Nat) (h : adaptive l E r) : commit l E r := by
 obtain ⟨p,pr,a,b,_,c⟩ := h (fun _ => false)
 rw [zeroBit] at c
 have pos := positive l full p (chi p pr) b
 have s := allSizes l p
 refine ⟨p,pr,(criterion l nd p r).mpr ?_⟩
 apply Classical.byContradiction; intro no
 have low (x y : Col) (ne : x ≠ y) : r < (size l p x + size l p y)/2 :=
   Nat.lt_of_not_ge (fun t => no ⟨x,y,ne,t⟩)
 have := low 0 1 (by decide)
 have := low 0 2 (by decide)
 have := low 1 2 (by decide)
 rcases cover 0 1 2 b (by unfold D; decide) with rfl|rfl|rfl <;> omega
abbrev N := Fin 7
def vs : List N := [0,1,2,3,4,5,6]
def edges : List (N × N) := [(0,2),(0,3),(2,3),(0,4),(2,4),(3,5),(0,6),(1,6),(5,6)]
def E7 (x y : N) := (x,y) ∈ edges ∨ (y,x) ∈ edges
def word (z : Col) (v : N) : Col :=
 if v = 2 then 1 else if v = 3 ∨ v = 4 then 2 else if v = 6 then z else 0
theorem legal (z : Col) (h : z = 1 ∨ z = 2) : proper E7 (word z) := by
 have test : ∀ x y : N, ((x,y) ∈ edges ∨ (y,x) ∈ edges) → word z x ≠ word z y := by
   rcases h with rfl|rfl <;> decide
 exact test
theorem chi7 (p : N → Col) (h : proper E7 p) : ∀ i, ∃ v, p v = i := by
 have d : D (p 0) (p 2) (p 3) :=
   ⟨h _ _ (.inl (by decide)),h _ _ (.inl (by decide)),h _ _ (.inl (by decide))⟩
 intro i; rcases cover _ _ _ i d with rfl|rfl|rfl
 · exact ⟨0,rfl⟩
 · exact ⟨2,rfl⟩
 exact ⟨3,rfl⟩
theorem cap (p : N → Col) (h : proper E7 p) (a : Col) : size vs p a ≤ 3 := by
 let b := fun i => bit (p i = a)
 have pair (i j) (e : E7 i j) : b i + b j ≤ 1 := by
   have ne := h _ _ e
   by_cases x : p i = a <;> by_cases y : p j = a <;> simp [b,bit,x,y] <;> simp_all
 have u := pair 0 2 (.inl (by decide))
 have v := pair 0 4 (.inl (by decide))
 have w := pair 2 4 (.inl (by decide))
 have x := pair 3 5 (.inl (by decide))
 have y := pair 1 6 (.inl (by decide))
 have aux (i : N) (l : List N) : size (i::l) p a = b i + size l p a := by
   by_cases e : p i = a <;> simp [size,List.filter_cons,e,b,bit,Nat.add_comm]
 simp only [vs,aux,show size [] p a=0 from rfl]
 omega
theorem ahead : adaptive vs E7 1 := by
 intro m
 let x := (m 2).toNat
 let y := (m 6).toNat
 let z := (m 3).toNat+(m 4).toNat
 have one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
 have s1 : ones vs (word 1) 1 m = x+y := by
   cases h : m 2 <;> cases k : m 6 <;> simp [ones,vs,List.filter_cons,word,x,y,h,k] <;> decide
 have s2 : ones vs (word 1) 2 m = z := by
   cases h : m 3 <;> cases k : m 4 <;> simp [ones,vs,List.filter_cons,word,z,h,k] <;> decide
 have s3 : ones vs (word 2) 1 m = x := by
   cases h : m 2 <;> simp [ones,vs,List.filter_cons,word,x,h] <;> decide
 have s4 : ones vs (word 2) 2 m = z+y := by
   cases h : m 3 <;> cases k : m 4 <;> cases g : m 6 <;>
     simp [ones,vs,List.filter_cons,word,z,y,h,k,g] <;> decide
 have aa : size vs (word 1) 1 = 2 := by decide
 have bb : size vs (word 1) 2 = 2 := by decide
 have cc : size vs (word 2) 1 = 1 := by decide
 have dd : size vs (word 2) 2 = 3 := by decide
 rcases Gap.twoPartitions x y z (one _) (one _) (Nat.add_le_add (one _) (one _)) with t|t|t|t
 · exact ⟨_,legal 1 (by simp),1,2,by decide,by unfold pay;rw [s1,s2,bb];exact t⟩
 · exact ⟨_,legal 1 (by simp),2,1,by decide,by unfold pay;rw [s1,s2,aa];exact t⟩
 · exact ⟨_,legal 2 (by simp),1,2,by decide,by unfold pay;rw [s3,s4,dd];exact t⟩
 exact ⟨_,legal 2 (by simp),2,1,by decide,by unfold pay;rw [s3,s4,cc];exact t⟩
theorem seven :
 MasksFull.Minimum (adaptive vs E7) 1 ∧ MasksFull.Minimum (commit vs E7) 2 := by
 have nd : vs.Nodup := by decide
 have full : ∀ i : N, i ∈ vs := by decide
 refine ⟨⟨ahead,?_⟩,⟨?_,?_⟩⟩
 · intro r w
   obtain ⟨p,h,a,b,_,c⟩ := w (fun _ => false)
   rw [zeroBit] at c
   exact Nat.le_trans (positive vs full p (chi7 p h) b) c
 · refine ⟨_,legal 1 (by simp),(criterion _ nd _ _).mpr ⟨1,2,by decide,?_⟩⟩
   decide
 rintro r ⟨p,h,w⟩
 obtain ⟨a,b,ne,c⟩ := (criterion _ nd _ _).mp w
 have s := allSizes vs p;rw [show vs.length=7 from rfl] at s
 have := cap p h 0; have := cap p h 1; have := cap p h 2
 rcases cover 0 1 2 a (by unfold D;decide) with rfl|rfl|rfl <;>
   rcases cover 0 1 2 b (by unfold D;decide) with rfl|rfl|rfl <;> first | contradiction | omega
#print axioms fee
#print axioms radius
#print axioms small
#print axioms chi7
#print axioms seven
end Radius
