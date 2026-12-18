import Export
namespace Census
open Chain Boundary
theorem dedup (xs acc : List Nat) (h : acc.Nodup) :
    (List.eraseDups.loop xs acc).Nodup ∧
    ∀ x, x ∈ List.eraseDups.loop xs acc ↔ x ∈ xs ∨ x ∈ acc := by
  induction xs generalizing acc with
  | nil =>
    rw [List.eraseDups.loop]
    exact ⟨List.pairwise_reverse.mpr (List.Pairwise.imp (fun h => Ne.symm h) h),
      fun x => by simp⟩
  | cons y ys ih =>
    rw [List.eraseDups.loop]
    cases he : acc.elem y with
    | true =>
      have hy : y ∈ acc := by simpa using he
      refine ⟨(ih acc h).1,fun x => ?_⟩
      simp only [List.mem_cons,(ih acc h).2]
      by_cases e : x=y
      · simp [e,hy]
      · simp [e]
    | false =>
      have hy : y ∉ acc := by simpa using he
      have hh := ih (y::acc) (List.nodup_cons.mpr ⟨hy,h⟩)
      refine ⟨hh.1,fun x => ?_⟩
      simp only [List.mem_cons,hh.2]
      rw [or_assoc]; exact or_left_comm

theorem positions (cs : List Block) (r : Nat) (w : Word × Word) :
    let ps := ((cs.filter (accepts r w)).bind (mark r)).eraseDups
    ps.Nodup ∧ ∀ j, j ∈ ps ↔ ∃ c ∈ cs, accepts r w c = true ∧ j ∈ mark r c := by
  have d := dedup ((cs.filter (accepts r w)).bind (mark r)) [] (by simp)
  refine ⟨d.1,fun j => ?_⟩
  simp only [List.eraseDups,d.2,List.mem_bind,List.mem_filter,List.not_mem_nil,or_false,and_assoc]

def IsMin (r : Nat) (cs : List Block) (f : Nat × Nat → Nat) (v : Nat) :=
  (∀ w ∈ contexts r, v ≤ f (tally r cs w)) ∧
    ∃ w ∈ contexts r, v = f (tally r cs w)

theorem attains (r : Nat) (cs : List Block) (f : Nat × Nat → Nat) (sentinel v : Nat)
    (hr : r ≤ 2) (lt : v < sentinel)
    (eq : (row r cs).foldl (fun z x => min z (f x)) sentinel = v) : IsMin r cs f v := by
  have h := minimum f (row r cs) sentinel
  dsimp only at h
  rw [eq,everyContext r hr] at h
  refine ⟨fun w hw => h.2.1 _ (List.mem_map.mpr ⟨w,hw,rfl⟩),?_⟩
  obtain ⟨p,hp,e⟩ := h.2.2.resolve_left (Nat.ne_of_lt lt)
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
  exact ⟨w,hw,e⟩

theorem interpret (r : Nat) (cs : List Block) (n u v : Nat)
    (hr : r ≤ 2) (hu : u < cs.length+1) (hv : v < 6)
    (h : summaryRow r cs = [n,u,v]) :
    (contexts r).length = n ∧ IsMin r cs Prod.fst u ∧ IsMin r cs Prod.snd v := by
  simp only [summaryRow,List.cons.injEq] at h
  refine ⟨?_,attains _ _ _ _ _ hr hu h.2.1,attains _ _ _ _ _ hr hv h.2.2.1⟩
  simpa only [everyContext r hr,List.length_map] using h.1

theorem minima :
    let e := colors false
    let m := colors true
    ((contexts 0).length = 16 ∧ IsMin 0 e Prod.fst 16 ∧ IsMin 0 e Prod.snd 3) ∧
    ((contexts 1).length = 1536 ∧ IsMin 1 m Prod.fst 7 ∧ IsMin 1 m Prod.snd 3) ∧
    ((contexts 2).length = 16 ∧ IsMin 2 e Prod.fst 60 ∧ IsMin 2 e Prod.snd 5) := by
  have h := certified
  simp only [report,expected,List.cons_append,List.nil_append,List.cons.injEq] at h
  have he : (colors false).length=1098 := h.2.2.2.2.2.1.1
  have hm : (colors true).length=22452 := h.2.2.2.2.2.1.2.1
  exact ⟨interpret 0 _ 16 16 3 (by decide) (by rw [he]; decide) (by decide) h.2.2.1,
    interpret 1 _ 1536 7 3 (by decide) (by rw [hm]; decide) (by decide) h.2.2.2.1,
    interpret 2 _ 16 60 5 (by decide) (by rw [he]; decide) (by decide) h.2.2.2.2.1⟩
#print axioms minima
#print axioms positions
end Census
