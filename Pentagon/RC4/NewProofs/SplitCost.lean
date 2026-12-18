import StripCut
import Cuts
namespace Grid.Cut
open Node
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
abbrev localBit (b : Node → Bool) (i : Nat) := fun a => b (box i a)
def both (i : Nat) : Node × Node → Bool
| (box j _,box k _) => j==i && k==i
| _ => false
def pair : Node × Node → Nat × Nat
| (box _ a,box _ d) => (min a d,max a d)
| _ => (0,0)
theorem ordered : Wide.edges.all (fun e => decide (e.1<e.2 ∧ e.2<24))=true := by decide
theorem uniqueLinks : Wide.edges.Nodup := by decide
theorem countFilter (s : _root_.Cut.Side) (l : List (Nat × Nat)) :
    _root_.Cut.count s l = (l.filter (fun e => s e.1 != s e.2)).length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    unfold _root_.Cut.count at *
    rw [Pinning.total,ih,List.filter_cons]
    by_cases h : s e.1=s e.2 <;> simp [_root_.Cut.diff,h,Nat.add_comm]
variable {t : Nat} {b : Node → Bool} {c : Edges}
theorem internalBound (h : Covers t b c) (i : Nat) (hi : i<bc t) :
    _root_.Cut.count (localBit b i) Wide.edges ≤ (c.filter (both i)).length := by
  rw [countFilter]
  let f := fun e : Nat × Nat => localBit b i e.1 != localBit b i e.2
  have k : ∀ e ∈ Wide.edges.filter f, e ∈ (c.filter (both i)).map pair := by
    rintro ⟨a,d⟩ he
    obtain ⟨m,n⟩ := List.mem_filter.mp he
    obtain ⟨u,w⟩ := of_decide_eq_true (List.all_eq_true.mp ordered _ m)
    change a<d at u
    change d<24 at w
    have ne : b (box i a) ≠ b (box i d) := by simpa [f,localBit] using n
    rcases (h (box i a) (box i d)).mp ⟨⟨⟨hi,by omega⟩,⟨hi,w⟩,rfl,.inl m⟩,ne⟩ with z|z
    · exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨z,by simp [both]⟩,by simp [pair]; omega⟩
    · exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨z,by simp [both]⟩,by simp [pair]; omega⟩
  simpa only [List.length_map] using subsetSize (uniqueLinks.sublist (List.filter_sublist Wide.edges)) k
def model (v : Bool) (l : List Nat) (j : Nat) := if j ∈ l then !v else v
def expensive (v : Bool) (l : List Nat) :=
  decide (3 ≤ _root_.Cut.count (model v l) Wide.edges)
theorem prices : [true,false].all (fun v => (List.range 24).all (fun i =>
    expensive v [i] && (List.range 24).all (fun j => expensive v [i,j])))=true := by native_decide
abbrev exceptions (s : _root_.Cut.Side) (v : Bool) := Sharp.exceptional false s v
theorem exceptionMem (s : _root_.Cut.Side) (v : Bool) (j : Nat) :
    j ∈ exceptions s v ↔ j<24 ∧ s j≠v := by
  simp [exceptions,Sharp.exceptional,_root_.Cut.size]
theorem splitPrice (s : _root_.Cut.Side) (h : _root_.Cut.count s Wide.edges ≤ 4)
    (splitB : ∃ a, a<24 ∧ s a ≠ s 0) :
    ∃ v, (exceptions s v).length ≤ 2 ∧ 3 ≤ _root_.Cut.count s Wide.edges := by
  obtain ⟨v,p⟩ := Sharp.block false s h
  have k : (exceptions s v).length≤2 := by
    rcases p with u|⟨i,j,u,_⟩
    · exact Nat.le_trans u (by decide)
    · rw [show exceptions s v=[i,j] from u]; simp
  refine ⟨v,k,?_⟩
  have price : expensive v (exceptions s v)=true := by
    have q := List.all_eq_true.mp prices v (by cases v <;> simp)
    have mem := exceptionMem s v
    generalize exceptions s v = l at mem k ⊢
    match l with
    | [] =>
      obtain ⟨a,u,w⟩ := splitB
      have same (j) (hj : j<24) : s j=v := by
        apply Classical.byContradiction
        intro z
        exact List.not_mem_nil _ ((mem j).mpr ⟨hj,z⟩)
      exact False.elim (w ((same a u).trans (same 0 (by decide)).symm))
    | [i] => exact ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp q i (List.mem_range.mpr ((mem i).mp (by simp)).1))).1
    | [i,j] =>
      have a := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp q i (List.mem_range.mpr ((mem i).mp (by simp)).1))).2
      exact List.all_eq_true.mp a j (List.mem_range.mpr ((mem j).mp (by simp)).1)
    | _::_::_::_ => simp at k
  have r := _root_.Cut.prune (model v (exceptions s v)) s [] Wide.edges 24 (by
    intro e u
    exact of_decide_eq_true (List.all_eq_true.mp Grid.bounds _ u)) (by
    intro j hj _
    simp [model,exceptionMem,hj]
    cases v <;> cases s j <;> decide)
  have eq : _root_.Cut.fixed [] Wide.edges=Wide.edges := by
    unfold _root_.Cut.fixed
    exact List.filter_eq_self.mpr (by simp)
  rw [eq] at r
  exact Nat.le_trans (of_decide_eq_true price) r
#print axioms splitPrice
end Grid.Cut
