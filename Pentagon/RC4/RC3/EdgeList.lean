import Dual
namespace Layout
open Chain Cut Pinning
abbrev Arc := Vertex × Vertex
def pack (f : Nat → List Arc) : Nat → List Arc
  | 0 => []
  | n+1 => pack f n ++ f n
theorem packed (f : Nat → List Arc) (n : Nat) (e : Arc) :
    e ∈ pack f n ↔ ∃ i, i<n ∧ e ∈ f i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,List.mem_append,ih]
    constructor
    · rintro (⟨i,h,t⟩|h)
      · exact ⟨i,by omega,t⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,h,t⟩
      by_cases hi : i=n
      · exact Or.inr (hi ▸ t)
      · exact Or.inl ⟨i,by omega,t⟩
theorem distinctPack (f : Nat → List Arc) (n : Nat) (nd : ∀ i, (f i).Nodup)
    (idx : ∀ i, ∀ e ∈ f i, e.1.1=i) : (pack f n).Nodup := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack]
    refine List.pairwise_append.mpr ⟨ih,nd n,?_⟩
    rintro e h _ g rfl
    obtain ⟨i,hi,he⟩ := (packed _ _ _).mp h
    have := idx i _ he
    have := idx n _ g
    omega
def inner (b i : Nat) : List Arc :=
  (links (mid b i)).map (fun e => ((i,e.1),(i,e.2)))
def outer (i : Nat) : List Arc :=
  (List.range 6).map fun j => ((i,start i+j),(i+1,perm j))
def edges (b : Nat) := pack (inner b) b ++ pack outer (b-1)
theorem ordered : ∀ m : Bool, (links m).Nodup ∧
    (links m).all (fun e => e.1<e.2)=true := by native_decide
theorem noDups (b : Nat) : (edges b).Nodup := by
  have p (i : Nat) : (inner b i).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (ordered (mid b i)).1
    rintro ⟨a,c⟩ ⟨d,e⟩ h he
    simp at he; exact h (by simp [he])
  have t (i : Nat) : (outer i).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_range 6)
    intro a c h he; simp at he; exact h he.1
  have idx (i) (e) (h : e ∈ inner b i) : e.1.1=i := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; rfl
  have idy (i) (e) (h : e ∈ outer i) : e.1.1=i := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; rfl
  refine List.pairwise_append.mpr ⟨distinctPack _ _ p idx,distinctPack _ _ t idy,?_⟩
  rintro e h _ g rfl
  obtain ⟨i,_,he⟩ := (packed _ _ _).mp h
  obtain ⟨j,_,hg⟩ := (packed _ _ _).mp g
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  obtain ⟨k,_,eq⟩ := List.mem_map.mp hg
  simp at eq; omega
theorem listed (b : Nat) (x y : Vertex) :
    (x,y) ∈ edges b ↔ (x.1<b ∧ x.1=y.1 ∧ (x.2,y.2) ∈ links (mid b x.1)) ∨
    (y.1<b ∧ cross x y) := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  simp only [edges,List.mem_append,packed,cross]
  constructor
  · rintro (⟨r,hr,h⟩|⟨r,hr,h⟩)
    · obtain ⟨⟨u,v⟩,he,hv⟩ := List.mem_map.mp h
      simp at hv
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := hv
      exact Or.inl ⟨hr,rfl,he⟩
    · obtain ⟨a,ha,hv⟩ := List.mem_map.mp h
      simp at hv
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := hv
      exact Or.inr ⟨by omega,a,List.mem_range.mp ha,rfl,rfl,rfl⟩
  · rintro (⟨h,rfl,he⟩|⟨h,a,ha,hu,hk,hl⟩)
    · exact Or.inl ⟨_,h,List.mem_map.mpr ⟨_,he,rfl⟩⟩
    · exact Or.inr ⟨i,by omega,List.mem_map.mpr ⟨a,List.mem_range.mpr ha,by simp [hu,hk,hl,start]⟩⟩
theorem soundEdge {b x y} (h : (x,y) ∈ edges b) : adj b x y := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  rcases (listed _ _ _).mp h with ⟨hi,e,he⟩|⟨hk,a,ha,hu,he,hl⟩
  · change i=k at e; subst k; exact internalAdj hi (Or.inl he)
  · change k=i+1 at he
    change j=start i+a at hu
    change l=perm a at hl
    change k<b at hk
    refine ⟨⟨by change i<b; omega,?_⟩,⟨hk,?_⟩,Or.inr (Or.inl ⟨a,ha,hu,he,hl⟩)⟩
    · change j<size (mid b i)
      unfold start at hu; unfold size; split at hu <;> split <;> omega
    · change l<size (mid b k)
      have := permRange ha; unfold size; split <;> omega
theorem exactEdges (b x y) : adj b x y ↔ (x,y) ∈ edges b ∨ (y,x) ∈ edges b := by
  constructor
  · rintro ⟨hx,hy,⟨h,h'|h'⟩|h|h⟩
    · exact Or.inl ((listed _ _ _).mpr (Or.inl ⟨hx.1,h,h'⟩))
    · exact Or.inr ((listed _ _ _).mpr (Or.inl ⟨hy.1,h.symm,by rw [← h]; exact h'⟩))
    · exact Or.inl ((listed _ _ _).mpr (Or.inr ⟨hy.1,h⟩))
    · exact Or.inr ((listed _ _ _).mpr (Or.inr ⟨hx.1,h⟩))
  · rintro (h|h)
    · exact soundEdge h
    · exact flip (soundEdge h)
theorem direction {b x y} (h : (x,y) ∈ edges b) :
    x.1<y.1 ∨ x.1=y.1 ∧ x.2<y.2 := by
  rcases (listed _ _ _).mp h with ⟨_,e,h⟩|⟨_,_,_,_,e,_⟩
  · exact Or.inr ⟨e,of_decide_eq_true (List.all_eq_true.mp (ordered _).2 _ h)⟩
  · omega
end Layout
