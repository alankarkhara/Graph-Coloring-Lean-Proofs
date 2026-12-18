import Shore
namespace Grid.Cut
open Node V
set_option maxHeartbeats 1800000
def Uniform (t : Nat) (b : Node → Bool) :=
  ∀ i, i<bc t → ∀ a, a<24 → b (box i a)=b (box i 0)
def portTag : Node × Node → Nat
| (box _ a,_) => a
| (base (.s _ r),base (.o _ y)) => r%3 + 3*(y-r)
| _ => 6
variable {t : Nat} {b : Node → Bool} {c : Edges} {v : Bool}
theorem tagged (h : Covers t b c) {x y : Node} (hx : liveN t x) (hy : liveN t y)
    (e : WN t x y) (u : b x ≠ v) (w : b y=v) :
    portTag (x,y) ∈ (c.map (orient b (!v))).map portTag := by
  have z : b x = !v := by cases v <;> cases k : b x <;> simp_all
  apply List.mem_map.mpr
  refine ⟨(x,y),List.mem_map.mpr ?_,rfl⟩
  rcases (h x y).mp ⟨⟨hx,hy,e⟩,by rw [w]; exact u⟩ with k|k
  · exact ⟨_,k,by simp [orient,z]⟩
  · exact ⟨_,k,by simp [orient,w,reverseArc]⟩
def Plain (t : Nat) (b : Node → Bool) (v : Bool) :=
  ∀ x, live t x → b (base x) ≠ v → ∃ i r, x=.s i r
theorem zeroCenters (h : Covers t b c) (small : c.length≤4) (plain : Plain t b v)
    (unif : Uniform t b) (i : Nat) (hi : i<bc t) : b (box i 0)=v := by
  apply Classical.byContradiction
  intro ne
  have all : ∀ a ∈ List.range 6, a ∈ (c.map (orient b (!v))).map portTag := by
    intro a ha
    have k := List.mem_range.mp ha
    have u : b (box i a) ≠ v := by rw [unif i hi a (by omega)]; exact ne
    have l := realSite t i a hi k
    by_cases w : b (base (site t i a))=v
    · exact tagged h (x:=box i a) (y:=base (site t i a)) ⟨hi,by omega⟩ l ⟨hi,k,rfl⟩ u w
    obtain ⟨j,r,eq⟩ := plain _ l w
    have mod : r%3=a%3 := by
      unfold site at eq
      split at eq
      · cases eq; omega
      · simp only [rimEnd,hor] at eq
        repeat' first | contradiction | split at eq
    rw [eq] at w l
    change j<3*t+2 ∧ r<6*t at l
    let y := r+a/3
    have ly : live t (.o j y) := ⟨l.1,by omega⟩
    have m : b (base (.o j y))=v := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨_,_,f⟩ := plain _ ly bad
      contradiction
    have edge1 : edge (.s j r) (.o j y) := by simp [edge,y]; omega
    have z := tagged h (x:=base (.s j r)) (y:=base (.o j y)) l ly edge1 w m
    have p : portTag (base (.s j r),base (.o j y))=a := by simp [portTag,y]; omega
    rwa [p] at z
  have q := subsetSize (List.nodup_range 6) all
  simp at q; omega
theorem isolated (t : Nat) (l : List Node)
    (sub : ∀ x ∈ l, ∃ i r, x=base (.s i r)) : inside t l=0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,r,rfl⟩ := sub a (by simp)
    have k := fun x hx => sub x (List.mem_cons_of_mem _ hx)
    rw [inside,ih k,Nat.add_zero]
    clear ih sub
    induction l with
    | nil => rfl
    | cons x l f =>
      obtain ⟨j,s,rfl⟩ := k x (by simp)
      rw [degreeIn,f (fun y hy => k y (by simp [hy])),Nat.add_zero]
      unfold link; split
      · rename_i u; exact False.elim u
      rfl
theorem zeroCase (ht : 0<t) (h : Covers t b c) (small : c.length≤4)
    (plain : Plain t b v) (unif : Uniform t b) : (shore t b (!v)).length ≤ 1 := by
  have g := geometry t ht
  have d : (shore t b (!v)).Nodup := g.nodup.sublist (List.filter_sublist _)
  have m : ∀ x, x ∈ shore t b (!v) ↔ liveN t x ∧ b x=(!v) := by simp [shore,g.complete]
  have u := boundary g h (!v) _ d m
  have k : inside t (shore t b (!v))=0 := by
    apply isolated
    intro x hx
    obtain ⟨l,w⟩ := (m x).mp hx
    have ne : b x ≠ v := by rw [w]; simp
    cases x with
    | base a =>
      obtain ⟨i,r,rfl⟩ := plain a l ne
      exact ⟨i,r,rfl⟩
    | box i a =>
      exact False.elim (ne ((unif i l.1 a l.2).trans (zeroCenters h small plain unif i l.1)))
  omega
#print axioms zeroCase
end Grid.Cut
