import Interpret
import BlockGeometry
import Coloring
namespace Census
open Chain Cut Rank BlockGeometry
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem index (m : Bool) (j : Nat) : j ∈ order m ↔ j < size m := by
  have a : (order m).all (fun i => decide (i < size m)) = true ∧
     (List.range (size m)).all (fun i => (order m).contains i) = true := by
    cases m <;> decide
  exact ⟨fun h => of_decide_eq_true (List.all_eq_true.mp a.1 j h),
    fun h => by simpa using List.all_eq_true.mp a.2 j (List.mem_range.mpr h)⟩

theorem determined (m : Bool) (s t : Side)
    (h : ∀ u v, Internal m u v → diff (s u) (s v) = diff (t u) (t v))
    {x y : Nat} (p : Path m x y) (e : s x=t x) : s y=t y := by
  induction p with
  | refl => exact e
  | @step x y f =>
    have a := h x y f
    rw [e] at a
    revert a; cases t x <;> cases s y <;> cases t y <;> decide
  | trans _ _ ih ik => exact ik (ih e)

theorem cutInjective (m : Bool) (s t : Block) (hs : s ∈ cuts m) (ht : t ∈ cuts m)
    (h : ∀ u v, Internal m u v → diff (shore s u) (shore s v) =
      diff (shore t u) (shore t v)) : s = t := by
  obtain ⟨_,a,b,c⟩ := (cuts_iff m s).mp hs
  obtain ⟨_,d,e,f⟩ := (cuts_iff m t).mp ht
  funext j
  by_cases h' : j ∈ order m
  · have z := determined m _ _ h (root m j ((index m j).mp h')) (by simp [shore,a,d])
    have u := c j h'
    have v := f j h'
    have zz : s j=1 ↔ t j=1 := by simpa [shore] using congrArg (fun x => x=true) z
    omega
  · exact (b j h').symm.trans (e j h')

def normalize (m : Bool) (s : Side) : Block :=
  fun i => if i < size m then diff (s 0) (s i) else 0
theorem preserved (m : Bool) (s : Side) (u v : Nat) (h : Internal m u v) :
    diff (shore (normalize m s) u) (shore (normalize m s) v) = diff (s u) (s v) := by
  obtain ⟨a,b⟩ := Layout.labels h
  simp only [shore,normalize,if_pos a,if_pos b]
  cases s 0 <;> cases s u <;> cases s v <;> decide

theorem cutSurjective (m : Bool) (s : Side) (h : count s (links m) ≤ 4) :
    normalize m s ∈ cuts m := by
  apply cutComplete
  · have eq (es : List Edge) (sub : ∀ e ∈ es, e ∈ links m) :
        count (shore (normalize m s)) es = count s es := by
      induction es with
      | nil => rfl
      | cons e es ih =>
        have p := preserved m s e.1 e.2 (Or.inl (sub e (by simp)))
        have r := ih (fun x hx => sub x (by simp [hx]))
        simp only [count,Pinning.total] at r ⊢
        rw [p,r]
    rw [eq _ (fun _ h => h)]; exact h
  · simp [normalize,diff]
  · intro j hj; simp [normalize,← index,hj]
  · intro j hj; simp [normalize,(index m j).mp hj,diff]; split <;> decide
#print axioms cutInjective
#print axioms cutSurjective
end Census
