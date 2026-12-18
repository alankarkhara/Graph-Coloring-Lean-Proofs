import Witness
import Construct
namespace Layout
open Chain Cut
def wide (b : Nat) (ws : List Walk5) (w : Walk5) :=
  ∃ x y z, solution b ws x ∧ solution b ws y ∧ solution b ws z ∧
  observed x w ≠ observed y w ∧ observed x w ≠ observed z w ∧ observed y w ≠ observed z w
theorem main (b : Nat) (hb : 2≤b) (ws : List Walk5)
    (cycles : ∀ w ∈ ws, cycle b w) (viable : ∃ s, solution b ws s) :
    (∃ qs : List Walk5, qs.Nodup ∧ b-2*ws.length ≤ qs.length ∧
      ∀ w ∈ qs, cycle b w ∧ wide b ws w) ∧
    ((∀ w, cycle b w → ¬wide b ws w) → (30*b-12+71)/60 ≤ ws.length) := by
  have transfer (i : Nat) (_hi : i<b) (h : ¬narrow b (ws.map encode) i) :
      wide b ws (witness b i) := by
    have back (a) (ha : possible b (ws.map encode) i a) :
        ∃ s, solution b ws s ∧ observed s (witness b i)=a := by
      obtain ⟨s,hs,hr,he⟩ := ha
      refine ⟨s,⟨(equivalence b s).mpr hs,?_⟩,by rw [agrees,he]⟩
      intro w hw
      exact (preserves s w (locality (simple (cycles w hw)))).mp
        (hr _ (List.mem_map.mpr ⟨w,hw,rfl⟩))
    apply Classical.byContradiction
    intro hn
    apply h
    intro a c d ha hc hd
    obtain ⟨x,hx,ex⟩ := back a ha
    obtain ⟨y,hy,ey⟩ := back c hc
    obtain ⟨z,hz,ez⟩ := back d hd
    by_cases ac : a=c
    · exact Or.inl ac
    by_cases ad : a=d
    · exact Or.inr (Or.inl ad)
    by_cases cd : c=d
    · exact Or.inr (Or.inr cd)
    exact False.elim (hn ⟨x,y,z,hx,hy,hz,by rw [ex,ey]; exact ac,
      by rw [ex,ez]; exact ad,by rw [ey,ez]; exact cd⟩)
  obtain ⟨count,nd,free,_,bound⟩ := pinning b hb ws cycles viable
  constructor
  · have inj (is : List Nat) (h : is.Nodup) : (is.map (witness b)).Nodup := by
      induction is with
      | nil => simp
      | cons i is ih =>
        rw [List.nodup_cons] at h
        rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,ih h.2⟩
        intro he
        obtain ⟨j,hj,eq⟩ := List.mem_map.mp he
        exact h.1 (distinct b j i eq ▸ hj)
    refine ⟨_,inj _ nd,by simpa using count,?_⟩
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact ⟨real b i (free i hi).1,transfer i (free i hi).1 (free i hi).2⟩
  · intro hn
    apply bound
    intro i hi
    exact Classical.byContradiction fun h => hn _ (real b i hi) (transfer i hi h)
#print axioms main
end Layout
