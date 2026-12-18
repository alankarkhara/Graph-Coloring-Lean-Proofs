import SplitCost
namespace Grid.Cut
open Node
set_option maxHeartbeats 2400000
variable {t : Nat} {b : Node → Bool} {c : Edges}
def Cross (t : Nat) (b : Node → Bool) (x y : Node) :=
  (liveN t x ∧ liveN t y ∧ WN t x y) ∧ b x ≠ b y
theorem flipCross (g : Geometry t) {x y : Node} (h : Cross t b x y) : Cross t b y x :=
  ⟨⟨h.1.2.1,h.1.1,g.symmetric _ _ h.1.2.2⟩,Ne.symm h.2⟩
theorem trim (g : Geometry t) (l : Edges)
    (sub : ∀ x y, Cross t b x y → (x,y) ∈ l ∨ (y,x) ∈ l) :
    ∃ d : Edges, Covers t b d ∧ d.length≤l.length := by
  let f := fun e : Node × Node => @decide (Cross t b e.1 e.2) (Classical.propDecidable _)
  refine ⟨l.filter f,?_,List.length_filter_le _ _⟩
  intro x y
  change Cross t b x y ↔ _
  simp only [List.mem_filter,f,decide_eq_true_eq]
  constructor
  · intro h
    exact (sub x y h).imp (fun m => ⟨m,h⟩) (fun m => ⟨m,flipCross g h⟩)
  · rintro (⟨_,h⟩|⟨_,h⟩)
    · exact h
    exact flipCross g h
def fill (b : Node → Bool) (i : Nat) (v : Bool) : Node → Bool
| box j a => if j=i then v else b (box j a)
| base w => b (base w)
def extra (t : Nat) (b : Node → Bool) (i : Nat) (v : Bool) :=
  (exceptions (localBit b i) v).map (fun a => (box i a,base (site t i a)))
theorem changed (i : Nat) (v : Bool) {x y : Node} (h : Cross t (fill b i v) x y)
    (ne : fill b i v x ≠ b x) : (x,y) ∈ extra t b i v := by
  cases x with
  | base => contradiction
  | box j a =>
    by_cases k : j=i
    · subst j
      obtain ⟨⟨u,_,p⟩,q⟩ := h
      cases y with
      | box l d =>
        have eq : i=l := p.1
        subst l; simp [fill] at q
      | base w =>
        have eq : site t i a=w := p.2.2
        refine List.mem_map.mpr ⟨a,(exceptionMem _ _ _).mpr ⟨u.2,?_⟩,by rw [eq]⟩
        simpa [fill,localBit,ne_comm] using ne
    simp [fill,k] at ne
theorem outside {i : Nat} {v : Bool} {x y : Node} (h : Cross t (fill b i v) x y) :
    both i (x,y)=false := by
  have ne := h.2
  cases x <;> cases y <;> simp [both] <;> intro k u <;> subst_vars <;> simp_all [fill]
theorem partitionLength (l : Edges) (i : Nat) :
    (l.filter (both i)).length+(l.filter (fun e => !(both i e))).length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases q : both i a <;> simp [List.filter_cons,q] <;> omega
theorem roundDown (g : Geometry t) (h : Covers t b c) (small : c.length≤4)
    (i : Nat) (hi : i<bc t) (p : ∃ a, a<24 ∧ b (box i a) ≠ b (box i 0)) :
    ∃ v, (exceptions (localBit b i) v).length≤2 ∧
      ∃ d : Edges, Covers t (fill b i v) d ∧ d.length<c.length := by
  have k := internalBound h i hi
  have z := partitionLength c i
  obtain ⟨v,u,w⟩ := splitPrice (localBit b i) (by exact Nat.le_trans k (by omega)) p
  let l := c.filter (fun e => !(both i e)) ++ extra t b i v
  have pay : ∀ x y, Cross t (fill b i v) x y → (x,y) ∈ l ∨ (y,x) ∈ l := by
    intro x y r
    by_cases a : fill b i v x=b x
    · by_cases d : fill b i v y=b y
      · have ne := r.2
        rw [a,d] at ne
        rcases (h x y).mp ⟨r.1,ne⟩ with f|f
        · exact .inl (List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨f,by simp [outside r]⟩)))
        · exact .inr (List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨f,by simp [outside (flipCross g r)]⟩)))
      exact .inr (List.mem_append.mpr (.inr (changed i v (flipCross g r) d)))
    exact .inl (List.mem_append.mpr (.inr (changed i v r a)))
  obtain ⟨d,m,n⟩ := trim g l pay
  simp only [l,List.length_append,extra,List.length_map] at n
  exact ⟨v,u,d,m,by omega⟩
#print axioms roundDown
end Grid.Cut
