import Minima7
namespace Grid
open Node
variable {t : Nat}
structure LinkedBags (t : Nat) where
  tree : Tree
  bag : Nat → List Node
  part : ∀ x, liveN t x → Span tree (fun i => x ∈ bag i)
  cover : ∀ x y, liveN t x → liveN t y → WN t x y → ∃ i, x ∈ bag i ∧ y ∈ bag i
def restrictCore (D : LinkedBags t) : Bags t :=
  ⟨D.tree,fun v i => base v ∈ D.bag i,fun v hv => D.part (base v) hv,
    fun x y a b c => D.cover (base x) (base y) a b c⟩
def chainTree : Tree := ⟨Nat.le,id,Nat.le_refl,fun x y => Nat.le_trans x y,fun _ _ h => h⟩
def hasWidth (t k : Nat) := ∃ D : LinkedBags t, ∀ i, (D.bag i).length≤k+1
def hasPathWidth (t k : Nat) := ∃ D : LinkedBags t, D.tree=chainTree ∧ ∀ i, (D.bag i).length≤k+1
theorem widthLower {k : Nat} (h : hasWidth t k) : 6*t≤k := by
  obtain ⟨D,m⟩ := h
  obtain ⟨i,f,hf,inj⟩ := wide (restrictCore D)
  let F := fun j : Nat => if e : j<6*t+1 then base (f ⟨j,e⟩) else base (.e 0 0)
  have nd := ndImage (List.range (6*t+1)) F (List.nodup_range _) (by
    intro a ha b hb e
    have u := List.mem_range.mp ha
    have v := List.mem_range.mp hb
    simp [F,u,v] at e
    exact congrArg Fin.val (inj _ _ e))
  have z := Cut.subsetSize (m:=D.bag i) nd (by
    intro x hx
    obtain ⟨j,v,rfl⟩ := List.mem_map.mp hx
    have w := List.mem_range.mp v
    rw [show F j=base (f ⟨j,w⟩) from dif_pos w]
    exact (hf _).2)
  rw [List.length_map,List.length_range] at z
  have := m i
  omega
theorem widths (t : Nat) :
    ∃ tw pw, Minimum (hasWidth t) tw ∧ Minimum (hasPathWidth t) pw ∧ 6*t≤tw ∧ tw≤pw := by
  let D : LinkedBags t := ⟨chainTree,fun _ => vertices t,
    fun x h => ⟨0,(enumerates _ _).mpr h,fun i _ => Nat.zero_le i,fun _ _ _ _ _ => (enumerates _ _).mpr h⟩,
    fun x y a b _ => ⟨0,(enumerates _ _).mpr a,(enumerates _ _).mpr b⟩⟩
  have p : hasPathWidth t (vertices t).length := ⟨D,rfl,fun _ => Nat.le_succ _⟩
  obtain ⟨pw,u⟩ := minimumExists _ _ p
  have tr : hasWidth t pw := by
    obtain ⟨d,_,k⟩ := u.1
    exact ⟨d,k⟩
  obtain ⟨tw,v⟩ := minimumExists _ _ tr
  exact ⟨tw,pw,v,u,widthLower v.1,v.2 pw tr⟩
#print axioms widths
end Grid
