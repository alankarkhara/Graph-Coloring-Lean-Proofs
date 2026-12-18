import Coloring
import Multiplicity
import Span
import Compile
namespace Layout
open Chain Cut Pinning
def cycle (b : Nat) (w : Walk5) :=
  adj b w.a w.b ∧ adj b w.b w.c ∧ adj b w.c w.d ∧ adj b w.d w.e ∧
  adj b w.e w.a ∧ [w.a,w.b,w.c,w.d,w.e].Nodup
theorem simple {b w} (h : cycle b w) : SimpleFive w := by
  obtain ⟨a,c,d,e,f,h⟩ := h
  simp only [List.nodup_cons,List.mem_cons,not_or] at h
  refine ⟨coarse a,coarse c,coarse d,coarse e,coarse f,?_,?_,?_,?_,?_⟩
  all_goals simp_all
  · exact Ne.symm h.1.2.2.1
  · exact Ne.symm h.2.1.2.2
def solution (b : Nat) (ws : List Walk5) (s : State) :=
  Coloring b s ∧ ∀ w ∈ ws, runTest w s
theorem pinning (b : Nat) (hb : 2≤b) (ws : List Walk5)
    (cycles : ∀ w ∈ ws, cycle b w) (viable : ∃ s, solution b ws s) :
    let free := freeList b (ws.map encode)
    b - 2*ws.length ≤ free.length ∧ free.Nodup ∧
    (∀ i ∈ free, i<b ∧ ¬narrow b (ws.map encode) i) ∧
    (∃ f : Nat → State, (∀ t, t<3^(b-2*ws.length) → solution b ws (f t)) ∧
      ∀ t u, t<3^(b-2*ws.length) → u<3^(b-2*ws.length) →
      signatures (List.range b) b (f t) = signatures (List.range b) b (f u) → t=u) ∧
    ((∀ i, i<b → narrow b (ws.map encode) i) → (30*b-12+71)/60 ≤ ws.length) := by
  let ps := ws.map encode
  have eq (s : State) : solution b ws s ↔ GoodChain b s ∧ respects ps s := by
    unfold solution
    rw [equivalence]
    apply and_congr_right
    intro _
    constructor
    · intro h p hp
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
      exact (preserves s w (locality (simple (cycles w hw)))).mpr (h w hw)
    · intro h w hw
      exact (preserves s w (locality (simple (cycles w hw)))).mp
        (h _ (List.mem_map.mpr ⟨w,hw,rfl⟩))
  obtain ⟨s,hs⟩ := viable
  obtain ⟨hg,hr⟩ := (eq s).mp hs
  have len : ps.length=ws.length := List.length_map _ _
  have count := freeCount b ps
  rw [len] at count
  refine ⟨count,distinctFilter _ _ (List.nodup_range b),?_,?_,?_⟩
  · intro i hi
    obtain ⟨hmem,hzero⟩ := List.mem_filter.mp hi
    have hl := List.mem_range.mp hmem
    exact ⟨hl,untouched hg hr hl (noHit i ps (of_decide_eq_true hzero))⟩
  · have mult := multiplicity b ps s hg hr
    rw [len] at mult
    obtain ⟨f,hf,hin⟩ := mult
    refine ⟨f,fun t ht => (eq _).mpr (hf t ht),?_⟩
    intro t u ht hu he
    apply hin t u ht hu
    apply List.map_congr_left
    intro i hi
    exact List.map_inj_left.mp he i (List.mem_filter.mp hi).1
  · intro h
    have base := pinLowerBound b ps s hg hr h
    omega
#print axioms pinning
end Layout
