import Forest
namespace Exchange
open Classical Expansion Switch Splice Tally
variable {V : Type} {vs : List V} {E : V → V → Prop} {side : V → Bool} {d : Nat}
noncomputable def bit (p : Prop) : Nat := if p then 1 else 0
noncomputable def two (l : List V) (f : V → V → Nat) := total (fun i => total (f i) l) l
theorem plus (l : List V) (f g : V → V → Nat) :
 two l (fun i j => f i j + g i j) = two l f + two l g := by
 unfold two; simp only [addTotal]
theorem le (l : List V) {f g : V → V → Nat} (h : ∀ i j, f i j ≤ g i j) :
 two l f ≤ two l g := Expansion.compare _ (fun i => Expansion.compare _ (h i))
theorem times (l : List V) (f : V → V → Nat) (c : Nat) :
 two l (fun i j => c*f i j) = c*two l f := by
 unfold two; simp only [scale]
theorem nilsum (l : List V) : total (fun _ => 0) l = 0 := by
 induction l <;> simp_all [total]
theorem niltwo (l : List V) : two l (fun _ _ => 0) = 0 := by simp [two,nilsum]
theorem row (deg : ∀ i, count vs (E i) = d) (A : V → Prop) :
 two vs (fun i j => bit (A i ∧ E i j)) = d*count vs A := by
 unfold two count; rw [← scale];congr 1; funext i
 by_cases a : A i
 · simpa [bit,mark,a,count] using deg i
 simp [bit,mark,a,nilsum]
theorem col (sym : Sym E) (deg : ∀ i, count vs (E i) = d) (A : V → Prop) :
 two vs (fun i j => bit (A j ∧ E i j)) = d*count vs A := by
 unfold two; rw [transpose,← row deg A];unfold two
 congr 1;funext i;congr 1;funext j
 rw [show E j i = E i j from propext ⟨sym _ _,sym _ _⟩]

def Outer (E : V → V → Prop) (side : V → Bool) (A : V → Prop) (x y u v : V) :=
 E u v ∧ side x ≠ side u ∧ ¬ A u ∧ ¬ A v ∧ ¬ ball E x 10 u ∧ ¬ ball E y 10 u

theorem plentiful (nd : vs.Nodup) (fin : ∀ i, i ∈ vs)
 (bal : ∀ t, 2*count vs (fun i => side i = t) = vs.length)
 (reg : Regular vs side d 10 E) (big : 16*(d+1)^10 ≤ vs.length)
 (A : V → Prop) (tiny : 16*count vs A ≤ vs.length) (x y : V) :
 d*vs.length ≤ 4*two vs (fun u v => bit (Outer E side A x y u v)) := by
 have b := volume nd fin reg.1.cap x 10
 have c := volume nd fin reg.1.cap y 10
 have h := le vs (f:=fun u v => bit (True ∧ E u v))
   (g:=fun u v => bit (Outer E side A x y u v) + bit (side u = side x ∧ E u v) +
    bit (A u ∧ E u v) + bit (A v ∧ E u v) + bit (ball E x 10 u ∧ E u v) +
    bit (ball E y 10 u ∧ E u v)) (by
     intro u v
     by_cases e : E u v
     · by_cases o : Outer E side A x y u v
       · simp [bit,o,e];omega
       unfold Outer at o
       simp only [bit,if_pos (And.intro trivial e)]
       by_cases a : side u = side x
       · simp [a,e];omega
       by_cases f : A u
       · simp [f,e];omega
       by_cases g : A v
       · simp [g,e];omega
       by_cases j : ball E x 10 u
       · simp [j,e];omega
       have k : ball E y 10 u := by
         apply Classical.byContradiction;intro n;exact o ⟨e,Ne.symm a,f,g,j,n⟩ <;> omega
       simp [k,e]
     simp [bit,e])
 simp only [plus,col reg.1.sym reg.2,row reg.2,fullCount] at h
 have m := Nat.mul_le_mul_left d (show
    4*(count vs (fun i => side i = side x) + count vs A + count vs A +
      count vs (ball E x 10) + count vs (ball E y 10)) ≤ 3*vs.length by
       have := bal (side x);omega)
 simp only [Nat.mul_add,Nat.mul_left_comm d 4,Nat.mul_left_comm d 3] at m
 omega

def Level (l : List V) (A : V → Prop) (i : Nat) (G : V → V → Prop) :=
 2*i ≤ arcs l G A A + 1

def Out (l : List V) (side : V → Bool) (A : V → Prop) (i : Nat)
 (x y u v : V) (G : V → V → Prop) :=
 Level l A (i+1) G ∧ A x ∧ G x y ∧ A y ∧ Outer G side A x y u v

def In (l : List V) (A : V → Prop) (i : Nat) (x y u v : V) (G : V → V → Prop) :=
 Level l A i G ∧ (A x ∧ G x u) ∧ (A y ∧ G y v)

variable {A : V → Prop} {i : Nat} {x y u v : V}
theorem move (reg : Regular vs side d 10 E) (o : Out vs side A i x y u v E) :
 Move E side 10 x y u v := by
 obtain ⟨_,_,e,_,f,a,_,_,b,c⟩ := o
 exact ⟨e,f,a,away b,away c,adjacentFar c (reg.1.sym _ _ f)⟩

theorem target (nd : vs.Nodup) (fin : ∀ j, j ∈ vs)
 (reg : Regular vs side d 10 E) (o : Out vs side A i x y u v E) :
 Regular vs side d 10 (swap E x y u v) ∧ In vs A i x y u v (swap E x y u v) := by
 have m := move reg o
 have z := swapDelta nd fin reg (by decide) m A
 obtain ⟨l,a,_,b,_,_,c,f,_⟩ := o
 simp [cost,a,b,c,f] at z
 refine ⟨changes nd fin reg (by decide) m,?_,⟨a,.inl (.inr (.inl ⟨rfl,rfl⟩))⟩,
   ⟨b,.inr (.inl ⟨rfl,rfl⟩)⟩⟩
 unfold Level at *
 omega

theorem recover (reg : Regular vs side d 10 E) (m : Move E side 10 x y u v) :
 swap (swap E x y u v) x u y v = E := by
 have pair (a b : V) (h : E a b) (j k) (p : Pair a b j k) : E j k := by
   rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact h
   exact reg.1.sym _ _ h
 funext j k;apply propext
 constructor
 · rintro ((⟨⟨((z|z)|z),a⟩,b⟩|z)|z)
   · exact z.1.1
   · exact (a z).elim
   · exact (b z).elim
   · exact pair _ _ m.xy j k z
   exact pair _ _ m.uv j k z
 intro e
 by_cases a : Pair x y j k
 · exact .inl (.inr a)
 by_cases b : Pair u v j k
 · exact .inr b
 have no (r s : V) (h : Far E 10 r s) (p : Pair r s j k) : False := by
   have n := (separated (by decide) h).2
   rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact n e
   exact n (reg.1.sym _ _ e)
 exact .inl (.inl ⟨⟨.inl (.inl ⟨⟨e,a⟩,b⟩),no _ _ m.xu⟩,no _ _ m.yv⟩)

theorem injectCount {W : Type} (L R : List W) (P Q : W → Prop) (f g : W → W)
 (nd : L.Nodup) (nr : R.Nodup)
 (h : ∀ a ∈ L, P a → f a ∈ R ∧ Q (f a) ∧ g (f a) = a) :
 count L P ≤ count R Q := by
 induction L generalizing Q with
 | nil => exact Nat.zero_le _
 | cons a L ih =>
   obtain ⟨n,t⟩ := List.nodup_cons.mp nd
   change mark P a + count L P ≤ _
   by_cases p : P a
   · obtain ⟨u,v,w⟩ := h a (by simp) p
     have z := remove nr u v
     have r := ih (fun j => Q j ∧ j ≠ f a) t (by
       intro j m b
       obtain ⟨e,q,y⟩ := h j (by simp [m]) b
       exact ⟨e,⟨q,fun eq => n (by rwa [← w,← eq,y])⟩,y⟩)
     rw [show mark P a = 1 by simp [mark,p]];omega
   simpa [mark,p] using ih Q t (fun j m => h j (by simp [m]))

noncomputable def four (l : List V) (f : V → V → V → V → Nat) :=
 two l (fun a b => two l (f a b))

theorem shuffle (l : List V) (f : V → V → V → V → Nat) :
 four l f = four l (fun x u y v => f x y u v) := by
 unfold four two
 congr 1;funext x
 exact transpose l l (fun y u => total (f x y u) l)

theorem product (l : List V) (f : V → V → Nat) :
 four l (fun x y u v => f x y * f u v) = two l f ^ 2 := by
 unfold four
 simp only [times]
 rw [Nat.pow_two]
 conv => lhs;arg 2;ext x y;rw [Nat.mul_comm]
 rw [times]

theorem forward (nd : vs.Nodup) (fin : ∀ j, j ∈ vs)
 (bal : ∀ t, 2*count vs (fun j => side j = t) = vs.length)
 (reg : Regular vs side d 10 E) (big : 16*(d+1)^10 ≤ vs.length)
 (tiny : 16*count vs A ≤ vs.length) (i : Nat) :
 d*((i+1)*vs.length)*mark (Level vs A (i+1)) E ≤
 4*four vs (fun x y u v => bit (Out vs side A i x y u v E)) := by
 by_cases h : Level vs A (i+1) E
 · rw [show mark (Level vs A (i+1)) E = 1 by simp [mark,h],Nat.mul_one]
   have b : i+1 ≤ arcs vs E A A := by unfold Level at h;omega
   rw [Nat.mul_left_comm, Nat.mul_comm (i+1)]
   apply Nat.le_trans (Nat.mul_le_mul_left _ b)
   change d*vs.length * two vs (fun x y => bit (A x ∧ E x y ∧ A y)) ≤ _
   unfold four
   rw [← times,← times]
   apply le
   intro x y
   by_cases p : A x ∧ E x y ∧ A y
   · simpa [Out,h,p.1,p.2.1,p.2.2,bit] using plentiful nd fin bal reg big A tiny x y
   rw [show bit (A x ∧ E x y ∧ A y) = 0 by simp [bit,p],Nat.mul_zero]
   exact Nat.zero_le _
 simp [mark,h]

theorem backward (reg : Regular vs side d 10 E) (A : V → Prop) (i : Nat) :
 four vs (fun x y u v => bit (In vs A i x y u v E)) ≤
 (d*count vs A)^2*mark (Level vs A i) E := by
 rw [shuffle]
 by_cases h : Level vs A i E
 · rw [show mark (Level vs A i) E = 1 by simp [mark,h],Nat.mul_one,
     ← row reg.2 A,← product]
   apply le;intro x u;apply le;intro y v
   by_cases a : A x ∧ E x u
   · by_cases b : A y ∧ E y v <;> simp [In,h,bit,a.1,a.2,b]
   simp [In,h,bit,a]
 simp [In,h,bit,mark,four,niltwo]

theorem commute {W : Type} (F : List W) (l : List V) (P : V → V → V → V → W → Prop) :
 total (fun E => four l (fun x y u v => bit (P x y u v E))) F =
 four l (fun x y u v => count F (P x y u v)) := by
 unfold four two
 rw [exchangeSum];congr 1;funext x
 rw [exchangeSum];congr 1;funext y
 rw [exchangeSum];congr 1;funext u
 rw [exchangeSum];rfl

theorem recurrence (nd : vs.Nodup) (fin : ∀ j, j ∈ vs)
 (bal : ∀ t, 2*count vs (fun j => side j = t) = vs.length)
 (hd : 0 < d) (big : 16*(d+1)^10 ≤ vs.length)
 {F : List (V → V → Prop)} (nf : F.Nodup)
 (all : ∀ G, G ∈ F ↔ Regular vs side d 10 G)
 (tiny : 16*count vs A ≤ vs.length) (i : Nat) :
 (i+1)*vs.length*count F (Level vs A (i+1)) ≤
 4*d*(count vs A)^2*count F (Level vs A i) := by
 have b := Selection.sumOn F _ _ (fun G e => forward nd fin bal ((all G).mp e) big tiny i)
 have c := Selection.sumOn F _ _ (fun G e => backward ((all G).mp e) A i)
 rw [scale,scale,commute] at b
 rw [scale,commute] at c
 have m : four vs (fun x y u v => count F (Out vs side A i x y u v)) ≤
    four vs (fun x y u v => count F (In vs A i x y u v)) := by
   apply le;intro x y;apply le;intro u v
   apply injectCount F F _ _ (fun G => swap G x y u v) (fun G => swap G x u y v) nf nf
   intro G e o
   have r := (all G).mp e
   obtain ⟨a,z⟩ := target nd fin r o
   exact ⟨(all _).mpr a,z,recover r (move r o)⟩
 have z := Nat.le_trans b (Nat.mul_le_mul_left 4 (Nat.le_trans m c))
 apply Nat.le_of_mul_le_mul_left _ hd
 unfold count
 rw [Nat.mul_pow,Nat.pow_two] at z
 simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at z ⊢
 exact z
end Exchange
#print axioms Exchange.recurrence
