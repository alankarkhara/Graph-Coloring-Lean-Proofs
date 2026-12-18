import Round
namespace Grid.Cut
open Node
variable {t : Nat} {b : Node → Bool} {c : Edges}
theorem shoreMem (g : Geometry t) (b : Node → Bool) (v : Bool) (x : Node) :
    x ∈ shore t b v ↔ liveN t x ∧ b x=v := by simp [shore,g.complete]
theorem restore (g : Geometry t) (i : Nat) (v w : Bool)
    (empty : (shore t (fill b i v) w).length=0)
    (fewEx : (exceptions (localBit b i) v).length≤2) :
    (shore t b w).length≤2 := by
  have nd : (shore t b w).Nodup := g.nodup.sublist (List.filter_sublist _)
  have sub : ∀ x ∈ shore t b w, x ∈ (exceptions (localBit b i) v).map (box i) := by
    intro x hx
    obtain ⟨u,k⟩ := (shoreMem g _ _ _).mp hx
    have ne : fill b i v x ≠ b x := by
      intro eq
      have p := List.length_pos_of_mem ((shoreMem g (fill b i v) w x).mpr ⟨u,eq.trans k⟩)
      omega
    cases x with
    | base => contradiction
    | box j a =>
      by_cases e : j=i
      · subst j
        refine List.mem_map.mpr ⟨a,(exceptionMem _ _ _).mpr ⟨u.2,?_⟩,rfl⟩
        simpa [fill,localBit,ne_comm] using ne
      simp [fill,e] at ne
  have := subsetSize nd sub
  rw [List.length_map] at this
  omega
theorem allShores {b : Node → Bool} {c : Edges} (ht : 0<t) (h : Covers t b c) (small : c.length≤4) :
    ∃ w, (shore t b w).length≤1 := by
  by_cases uniform : Uniform t b
  · exact uniformCut ht h small uniform
  have split : ∃ i, i<bc t ∧ ∃ a, a<24 ∧ b (box i a) ≠ b (box i 0) := by
    apply Classical.byContradiction
    intro bad
    apply uniform
    intro i hi a ha
    exact Classical.byContradiction (fun ne => bad ⟨i,hi,a,ha,ne⟩)
  obtain ⟨i,hi,p⟩ := split
  obtain ⟨v,fewEx,d,k,lt⟩ := roundDown (geometry t ht) h small i hi p
  obtain ⟨w,m⟩ := allShores ht k (by omega)
  have z := excludeSmall ht k (by omega) w
  have u := restore (b:=b) (geometry t ht) i v w (by omega) fewEx
  have q := excludeSmall ht h small w
  exact ⟨w,by omega⟩
termination_by c.length
theorem smallCut (ht : 0<t) (h : Covers t b c) (small : c.length≤4)
    (proper : ∀ w : Bool, ∃ x, liveN t x ∧ b x=w) :
    c.length=4 ∧ ∃ w : Bool, ∃ a : Node, liveN t a ∧
      ∀ x, liveN t x → (b x=w ↔ x=a) := by
  obtain ⟨w,k⟩ := allShores ht h small
  obtain ⟨a,p⟩ := proper w
  have mem := (shoreMem (geometry t ht) b w a).mpr p
  have pos := List.length_pos_of_mem mem
  have z := excludeSmall ht h small w
  refine ⟨by omega,w,a,p.1,?_⟩
  intro x hx
  constructor
  · intro eq
    have m := (shoreMem (geometry t ht) b w x).mpr ⟨hx,eq⟩
    generalize shore t b w=l at k mem m
    match l with
    | [] => contradiction
    | [u] => simp at mem m; exact m.trans mem.symm
    | _::_::_ => simp at k
  · intro e; rw [e]; exact p.2
theorem cutCertificate (t : Nat) (ht : 0<t) (b : Node → Bool) :
    ∃ c : Edges, c.Nodup ∧ (∀ x ∈ c, reverseArc x ∉ c) ∧ Covers t b c ∧
    (c.length≤4 → (∀ w : Bool, ∃ x, liveN t x ∧ b x=w) →
      c.length=4 ∧ ∃ w : Bool, ∃ a : Node, liveN t a ∧
        ∀ x, liveN t x → (b x=w ↔ x=a)) := by
  obtain ⟨c,d,r,h⟩ := crossingInventory t ht b
  exact ⟨c,d,r,h,smallCut ht h⟩
#print axioms cutCertificate
end Grid.Cut
