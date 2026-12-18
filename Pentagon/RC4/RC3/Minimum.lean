import Paper
namespace Paper
open Chain Layout Pinning
abbrev Fixing := Walk5 × Fin 5
def tests (ps : List Fixing) := ps.map fun p => prescribe p.1 p.2
def success (b : Nat) (qs : List Walk5) (ps : List Fixing) :=
  (ps.map Prod.fst).Pairwise (fun x y => ¬same x y) ∧
  (∀ p ∈ ps, p.1 ∈ qs) ∧ (∃ s, solution b (tests ps) s) ∧ delta b (tests ps) qs=0
def isMinimum (b : Nat) (qs : List Walk5) (k : Nat) :=
  (∃ ps, success b qs ps ∧ ps.length=k) ∧ ∀ ps, success b qs ps → k≤ps.length
theorem seed (b : Nat) (qs : List Walk5) (hq : complete b qs) :
    ∃ ps, success b qs ps := by
  let s := (build b b).state
  have hs : Coloring b s := (algorithm b).1
  have poss (w : Walk5) : ∃ k : Fin 5, cycle b w → observed s w=[k.val] := by
    by_cases h : cycle b w
    · have hm := (List.mem_filter.mp (entry (b:=b) (ws:=[]) h
        (show solution b [] s from ⟨hs,by simp⟩))).1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with he|he|he|he|he
      · exact ⟨0,fun _ => he⟩
      · exact ⟨1,fun _ => he⟩
      · exact ⟨2,fun _ => he⟩
      · exact ⟨3,fun _ => he⟩
      · exact ⟨4,fun _ => he⟩
    · exact ⟨0,fun hc => False.elim (h hc)⟩
  let f := fun w => (w,(poss w).choose)
  let ps := qs.map f
  refine ⟨ps,?_,?_,⟨s,hs,?_⟩,?_⟩
  · simpa [ps,f,List.map_map,Function.comp_def] using hq.2.1
  · intro p hp
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
    exact hw
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
    exact (poss w).choose_spec (hq.1 w hw)
  · have single (w : Walk5) (hw : w ∈ qs) : cost b (tests ps) w=0 := by
      have all (a) (ha : a ∈ support b (tests ps) w) : a=[(poss w).choose.val] := by
        have hh := (List.mem_filter.mp ha).2
        simp only [decide_eq_true_eq] at hh
        obtain ⟨t,ht,rfl⟩ := hh
        exact ht.2 (prescribe w (poss w).choose)
          (List.mem_map.mpr ⟨f w,List.mem_map_of_mem f hw,rfl⟩)
      have nd : (support b (tests ps) w).Nodup :=
        List.Nodup.sublist (List.filter_sublist _) (by decide)
      unfold cost
      generalize support b (tests ps) w=l at *
      match l with
      | [] => rfl
      | [_] => rfl
      | a::c::cs =>
        have he := (all a (by simp)).trans (all c (by simp)).symm
        exact False.elim ((List.nodup_cons.mp nd).1 (by simp [he]))
    have aux (xs : List Walk5) (sub : ∀ w ∈ xs, w ∈ qs) : total (cost b (tests ps)) xs=0 := by
      induction xs with
      | nil => rfl
      | cons w xs ih =>
        rw [total,single w (sub _ (by simp)),ih (fun y hy => sub y (by simp [hy]))]
    exact aux qs (fun _ h => h)
theorem least (p : Nat → Prop) (n) (h : p n) : ∃ k, p k ∧ ∀ m, p m → k≤m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : ∃ m, m<n ∧ p m
    · obtain ⟨m,hm,hp⟩ := he
      exact ih m hm hp
    · exact ⟨n,h,fun m hm => Nat.le_of_not_lt fun lt => he ⟨m,lt,hm⟩⟩
theorem pin (b : Nat) (hb : 2≤b) :
    ∃ qs k, complete b qs ∧ isMinimum b qs k ∧ (30*b-12+71)/60 ≤ k := by
  obtain ⟨qs,hq,hd⟩ := Layout.deficit b hb
  obtain ⟨ps,hp⟩ := seed b qs hq
  obtain ⟨k,⟨ts,ht,he⟩,hl⟩ := least (fun n => ∃ t, success b qs t ∧ t.length=n)
    ps.length ⟨ps,hp,rfl⟩
  refine ⟨qs,k,hq,⟨⟨ts,ht,he⟩,fun t h => hl _ ⟨t,h,rfl⟩⟩,?_⟩
  have hc (w) (hw : w ∈ tests ts) : cycle b w := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    exact (preserveCycle _ _ _).mpr (hq.1 _ (ht.2.1 _ hp))
  simpa [tests,he] using (hd _ hc ht.2.2.1).2 ht.2.2.2
#print axioms pin
end Paper
