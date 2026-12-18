import Main
namespace Layout
open Chain Pinning
noncomputable def support (b : Nat) (ws : List Walk5) (w : Walk5) :=
  [[0],[1],[2],[3],[4]].filter (fun a =>
    @decide (∃ s, solution b ws s ∧ observed s w=a) (Classical.propDecidable _))
theorem entry {b ws w s} (hw : cycle b w) (hs : solution b ws s) :
    observed s w ∈ support b ws w := by
  letI := Classical.propDecidable (∃ t, solution b ws t ∧ observed t w=observed s w)
  refine List.mem_filter.mpr ⟨?_,decide_eq_true (show ∃ t, solution b ws t ∧ observed t w=observed s w from ⟨s,hs,rfl⟩)⟩
  have a := genuine b s hs.1 w hw
  have finite : ∀ i j k l m : Fin 3, (minority i j k l m).length=1 →
      minority i j k l m ∈ [[0],[1],[2],[3],[4]] := by native_decide
  obtain ⟨x,y,z,u,v,_⟩ := hw
  exact finite ⟨_,hs.1.1 _ x.1⟩ ⟨_,hs.1.1 _ y.1⟩ ⟨_,hs.1.1 _ z.1⟩
    ⟨_,hs.1.1 _ u.1⟩ ⟨_,hs.1.1 _ v.1⟩ a
theorem threeMembers {α : Type} (l : List α) {x y z : α}
    (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l) (p : x≠y) (q : x≠z) (r : y≠z) :
    3≤l.length := by
  match l with
  | [] => contradiction
  | [_] => simp_all
  | [a,b] =>
    simp at hx hy hz
    rcases hx with rfl|rfl <;> rcases hy with h|h <;> rcases hz with g|g <;> simp_all
  | _::_::_::_ => simp
noncomputable def cost (b : Nat) (ws : List Walk5) (w : Walk5) :=
  (support b ws w).length-2
theorem atLeast {b ws w} (hw : cycle b w) (h : wide b ws w) : 1≤cost b ws w := by
  obtain ⟨x,y,z,hx,hy,hz,p,q,r⟩ := h
  have := threeMembers _ (entry hw hx) (entry hw hy) (entry hw hz) p q r
  unfold cost; omega
def reps (b : Nat) := (List.range b).map (witness b)
noncomputable def delta (b : Nat) (ws qs : List Walk5) := total (cost b ws) qs
theorem freeWide (b : Nat) (hb : 2≤b) (ws : List Walk5)
    (cycles : ∀ w ∈ ws, cycle b w) (viable : ∃ s, solution b ws s)
    (i : Nat) (hi : i ∈ freeList b (ws.map encode)) : wide b ws (witness b i) := by
    have h := ((pinning b hb ws cycles viable).2.2.1 i hi).2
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
theorem sumBound (b : Nat) (hb : 2≤b) (ws : List Walk5)
    (cycles : ∀ w ∈ ws, cycle b w) (viable : ∃ s, solution b ws s)
    (rest : List Walk5) : b-2*ws.length ≤ delta b ws (reps b ++ rest) := by
  let ps := ws.map encode
  obtain ⟨count,_,_,_,_⟩ := pinning b hb ws cycles viable
  have wideFree := freeWide b hb ws cycles viable
  have aux (is : List Nat) (sub : ∀ i ∈ is, i<b) :
      (is.filter (fun i => decide (total (hit i) ps=0))).length ≤
      total (cost b ws) (is.map (witness b) ++ rest) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have hi := sub i (by simp)
      have ht := ih (fun j hj => sub j (by simp [hj]))
      simp only [List.filter_cons,List.map_cons,List.cons_append]
      rw [total]
      split
      · rename_i hz
        have hw := wideFree i (List.mem_filter.mpr ⟨List.mem_range.mpr hi,hz⟩)
        have := atLeast (real b i hi) hw
        rw [List.length_cons]; omega
      · omega
  exact Nat.le_trans count (aux _ (fun _ h => List.mem_range.mp h))
#print axioms sumBound
end Layout
