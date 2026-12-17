import Selection
import Examples
namespace Forest
open Classical Critical Expansion Tally Switch Splice Breadth
variable {V : Type} {vs : List V} {E : V → V → Prop} {x y : V} {A : V → Prop}
theorem short (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (w : Walk E A x y) :
 ∃ n, Path E x y n ∧ n+1 ≤ count vs A := by
 have trip : ∃ n, Trip E A x y n := by
   induction w with
   | refl a => exact ⟨_,.start a⟩
   | edge _ e a ih => obtain ⟨_,t⟩ := ih; exact ⟨_,.next t e a⟩
 obtain ⟨_,t⟩ := trip
 obtain ⟨l,c,h,len⟩ := simplifyTrip t
 clear w t len
 induction c generalizing A with
 | single => exact ⟨_,.start trivial,contains (fin x) A (h x (by simp))⟩
 | @next i j L _ e ne ih =>
   have a := h j (by simp)
   obtain ⟨n,p,b⟩ := ih (A:=fun u => A u ∧ u ≠ j)
     (fun u m => ⟨h u (by simp [m]),fun eq => ne (eq ▸ m)⟩)
   have := remove nd (fin j) a
   exact ⟨_,.next p e trivial,by omega⟩

theorem split (vs : List V) (D A : V → Prop)
 (cl : ∀ i j, E i j → A i → A j → (D i ↔ D j)) :
 count vs (fun i => A i ∧ D i) + count vs (fun i => A i ∧ ¬ D i) = count vs A ∧
 arcs vs E (fun i => A i ∧ D i) (fun i => A i ∧ D i) +
 arcs vs E (fun i => A i ∧ ¬ D i) (fun i => A i ∧ ¬ D i) = arcs vs E A A := by
 constructor
 · unfold count;rw [← addTotal];congr 1;funext i;by_cases z : D i <;> simp [mark,z]
 unfold arcs;rw [← addTotal];congr 1;funext i;rw [← addTotal];congr 1;funext j
 by_cases a : A i
 · by_cases b : A j
   · by_cases e : E i j
     · by_cases z : D i <;> simp [mark,e,← cl i j e a b,z,a,b]
     simp [mark,e]
   simp [mark,b]
 simp [mark,a]

theorem tree (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (sym : Sym E)
 (loop : ∀ i, ¬ E i i) (long : Long E 10) (pos : 0 < count vs A) (lt : count vs A < 10) :
 arcs vs E A A + 2 ≤ 2*count vs A := by
 generalize eq : count vs A = n at pos lt ⊢
 induction n using Nat.strongRecOn generalizing A E with
 | ind n ih =>
   by_cases has : ∃ x y, A x ∧ A y ∧ E x y
   · obtain ⟨x,y,a,b,e⟩ := has
     let H := Cut E x y
     let D := Walk H A x
     have dx : D x := .refl a
     have dy : ¬ D y := by
       intro w
       obtain ⟨_,p,h⟩ := short nd fin w
       have := long x y e p
       omega
     have s : Sym H := cutSym sym
     obtain ⟨u,v⟩ := split (E:=H) vs D A (fun i j f ai aj =>
       ⟨fun z => .edge z f aj,fun z => .edge z (s _ _ f) ai⟩)
     have l := contains (fin x) (fun i => A i ∧ D i) ⟨a,dx⟩
     have r := contains (fin y) (fun i => A i ∧ ¬ D i) ⟨b,dy⟩
     have left := ih _ (by omega : count vs (fun i => A i ∧ D i) < n) s
       (fun i z => loop i z.1) (cutLong long) rfl l (by omega)
     have right := ih _ (by omega : count vs (fun i => A i ∧ ¬ D i) < n) s
       (fun i z => loop i z.1) (cutLong long) rfl r (by omega)
     have z := deltaCut nd fin (show x ≠ y from fun t => loop y (t ▸ e)) sym e A
     rw [show cost A x y = 2 by simp [cost,a,b]] at z
     change arcs vs E A A = arcs vs H A A + 2 at z
     omega
   have z : arcs vs E A A = 0 := by
     have aux (i) : count vs (fun j => A i ∧ E i j ∧ A j) = 0 :=
       Tally.zero _ (fun j _ h => has ⟨i,j,h.1,h.2.2,h.2.1⟩)
     change total (fun i => count vs (fun j => A i ∧ E i j ∧ A j)) vs = 0
     simp only [aux]
     generalize vs = us
     induction us <;> simp_all [total]
   omega

theorem small {F : List (V → V → Prop)} {side : V → Bool} {d : Nat}
 (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (reg : ∀ E ∈ F, Regular vs side d 10 E)
 (s : Nat) (pos : 0 < s) (lt : s < 10) : count F (Selection.Bad vs s) = 0 := by
 apply Tally.zero
 rintro E e ⟨A,a,b⟩
 have g := (reg E e).1
 have := tree nd fin g.sym (fun i z => g.bip i i z rfl) g.long (A:=A) (by omega) (by omega)
 omega

theorem subsets (l : List V) (s : Nat) :
 ∃ L : List (V → Prop), L.length = Tail.choose l.length s ∧
 ∀ A, count l A = s → ∃ B ∈ L, ∀ i ∈ l, A i ↔ B i := by
 induction l generalizing s with
 | nil =>
   cases s with
   | zero => exact ⟨[fun _ => False],rfl,fun _ _ => ⟨fun _ => False,by simp,by simp⟩⟩
   | succ s => exact ⟨[],rfl,fun _ e => by simp [count,total] at e⟩
 | cons x l ih =>
   cases s with
   | zero =>
     refine ⟨[fun _ => False],rfl,fun A e => ⟨fun _ => False,by simp,?_⟩⟩
     intro i m
     exact iff_false_intro (fun a => by have := contains m A a; omega)
   | succ s =>
     obtain ⟨L,h,p⟩ := ih s
     obtain ⟨K,g,q⟩ := ih (s+1)
     let f := fun (B : V → Prop) (i : V) => i = x ∨ B i
     let t := fun (B : V → Prop) (i : V) => i ≠ x ∧ B i
     refine ⟨L.map f ++ K.map t,by simp [h,g,Tail.choose],?_⟩
     intro A e
     change mark A x + count l A = _ at e
     by_cases a : A x
     · rw [show mark A x = 1 by simp [mark,a]] at e
       obtain ⟨B,b,c⟩ := p A (by omega)
       refine ⟨f B,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨B,b,rfl⟩)),?_⟩
       intro i m
       by_cases z : i = x
       · simp [f,z,a]
       simp [f,z,c i (by simpa [z] using m)]
     rw [show mark A x = 0 by simp [mark,a]] at e
     obtain ⟨B,b,c⟩ := q A (by omega)
     refine ⟨t B,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨B,b,rfl⟩)),?_⟩
     intro i m
     by_cases z : i = x
     · simp [t,z,a]
     simp [t,z,c i (by simpa [z] using m)]

theorem family {d : Nat} {side : V → Bool} (nd : vs.Nodup) (fin : ∀ i, i ∈ vs)
 (bal : ∀ t, count vs (fun i => side i = t) = count vs (fun i => side i = (!t)))
 (big : 2*(d+1)^10 < vs.length) :
 ∃ F : List (V → V → Prop), F.Nodup ∧ 0 < F.length ∧
   ∀ E, E ∈ F ↔ Regular vs side d 10 E := by
 let l := vs.bind (fun i => vs.map (fun j => (i,j)))
 have full (i j : V) : (i,j) ∈ l := List.mem_bind.mpr ⟨i,fin i,List.mem_map.mpr ⟨j,fin j,rfl⟩⟩
 let L := fun i => Classical.choose (subsets l i)
 have p := fun i => (Classical.choose_spec (subsets l i)).2
 let f := fun (B : V × V → Prop) (i j : V) => B (i,j)
 let R := ((List.range (l.length+1)).bind L).map f
 have all (E : V → V → Prop) : E ∈ R := by
   let A := fun z : V × V => E z.1 z.2
   obtain ⟨B,b,c⟩ := p (count l A) A rfl
   exact List.mem_map.mpr ⟨B,List.mem_bind.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le
    (countBound l A)),b⟩,by funext i j; exact propext (c _ (full i j)).symm⟩
 obtain ⟨F,n,m⟩ := Tally.select R (Regular vs side d 10)
 obtain ⟨E,g⟩ := Switch.regular nd fin bal (by decide : 3 ≤ 10) big
 have z := (m E).mpr ⟨all E,g⟩
 exact ⟨F,n,List.length_pos_of_mem z,fun H => by rw [m];simp [all]⟩
end Forest
#print axioms Forest.small
#print axioms Forest.family
