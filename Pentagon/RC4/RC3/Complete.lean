import Census
namespace Census
open Cut Chain Boundary
theorem exactPath (k : Nat) (p : Check) (todo : List Nat) (c d : Block)
    (h : d ∈ walk k p todo c) :
    p [] d = true ∧ (∀ i, i ∉ todo → d i = c i) ∧ (∀ i ∈ todo, d i < k) := by
  induction todo generalizing c with
  | nil =>
    simp only [walk] at h
    split at h
    · simp at h; subst d; simp_all
    · contradiction
  | cons i is ih =>
    rw [walk] at h
    split at h
    · obtain ⟨a,ha,h⟩ := List.mem_bind.mp h
      obtain ⟨ok,eq,lt⟩ := ih _ h
      refine ⟨ok,?_,?_⟩
      · intro j hj
        simp at hj
        simpa [put,hj.1] using eq j hj.2
      · intro j hj
        by_cases hj' : j ∈ is
        · exact lt j hj'
        · have : j = i := by simpa [hj'] using hj
          subst j
          rw [eq i hj']
          simpa [put] using List.mem_range.mp ha
    · contradiction

theorem exhaustive (k : Nat) (p : Check) (t : Block)
    (ok : ∀ todo c, (∀ j, j ∉ todo → c j = t j) → p todo c = true)
    (todo : List Nat) (c : Block) (agree : ∀ j, j ∉ todo → c j = t j)
    (lt : ∀ j ∈ todo, t j < k) : t ∈ walk k p todo c := by
  induction todo generalizing c with
  | nil =>
    have : c=t := funext fun j => agree j (by simp)
    rw [walk,if_pos (ok [] c agree),this]; simp
  | cons i is ih =>
    rw [walk,if_pos (ok _ _ agree)]
    refine List.mem_bind.mpr ⟨t i,List.mem_range.mpr (lt i (by simp)),ih _ ?_ ?_⟩
    · intro j hj
      by_cases e : j=i
      · simp [put,e]
      · simp [put,e,agree j (by simp [e,hj])]
    · exact fun j hj => lt j (by simp [hj])

theorem branches {α : Type} (f : Nat → List α) (xs : List Nat) (nd : xs.Nodup)
    (each : ∀ a, (f a).Nodup)
    (sep : ∀ a b x, x ∈ f a → x ∈ f b → a=b) :
    (xs.bind f).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at nd
    rw [List.bind_cons]
    apply List.pairwise_append.mpr
    refine ⟨each a,ih nd.2,?_⟩
    intro x hx y hy h
    obtain ⟨b,hb,hy⟩ := List.mem_bind.mp hy
    subst y
    exact nd.1 ((sep a b x hx hy).symm ▸ hb)

theorem unique (k : Nat) (p : Check) (todo : List Nat) (c : Block)
    (nd : todo.Nodup) : (walk k p todo c).Nodup := by
  induction todo generalizing c with
  | nil => rw [walk]; split <;> simp
  | cons i is ih =>
    rw [List.nodup_cons] at nd
    rw [walk]
    split
    · apply branches _ _ (List.nodup_range _) (fun _ => ih _ nd.2)
      intro a b x ha hb
      have l := (exactPath _ _ is (put c i a) x ha).2.1 i nd.1
      have r := (exactPath _ _ is (put c i b) x hb).2.1 i nd.1
      simpa [put] using l.symm.trans r
    · simp

theorem properComplete (m : Bool) (t : Block)
    (legal : ∀ e ∈ links m, t e.1 ≠ t e.2)
    (outside : ∀ j, j ∉ order m → 0 = t j)
    (lt : ∀ j ∈ order m, t j < 3) : t ∈ colors m := by
  refine exhaustive 3 (proper m) t ?_ _ _ outside lt
  intro todo c same
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨h,hs⟩ := List.mem_filter.mp he
  simp at hs
  simp [same _ hs.1,same _ hs.2,legal e h]

theorem cutComplete (m : Bool) (t : Block)
    (low : count (shore t) (links m) ≤ 4) (root : t 0=0)
    (outside : ∀ j, j ∉ order m → 0 = t j)
    (lt : ∀ j ∈ order m, t j < 2) : t ∈ cuts m := by
  refine exhaustive 2 (small m) t ?_ _ _ outside lt
  intro todo c same
  unfold small
  rw [Bool.and_eq_true]
  constructor
  · by_cases h : 0 ∈ todo
    · simp [h]
    · simp [same _ h,root]
  · have range : ∀ e ∈ links m, e.1 < size m ∧ e.2 < size m := by
      have a : (links m).all (fun e => e.1 < size m && e.2 < size m) = true := by
        cases m <;> native_decide
      simpa [List.all_eq_true] using a
    exact decide_eq_true (Nat.le_trans (prune (shore c) (shore t) todo _ _ range
      (fun j _ hj => by simp [shore,same j hj])) low)
variable {α : Type} [DecidableEq α]
def step (es : List (α × α)) (u v : α) := (u,v) ∈ es ∨ (v,u) ∈ es
theorem neighbor (es : List (α × α)) (x y : α) :
    y ∈ nbr es x ↔ step es x y := by
  rw [nbr,List.mem_filterMap]
  constructor
  · rintro ⟨⟨u,v⟩,h,e⟩
    dsimp at e
    split at e
    · simp at e; subst_vars; exact Or.inl h
    · split at e
      · simp at e; subst_vars; exact Or.inr h
      · contradiction
  · rintro (h|h)
    · exact ⟨(x,y),h,by simp⟩
    · exact ⟨(y,x),h,by by_cases h : x=y <;> simp [h]⟩
variable [LT α] [DecidableRel (fun a b : α => a < b)]
theorem canonical (vs : List α) (es : List (α × α)) (q : List α) :
    q ∈ cycles vs es ↔ ∃ a ∈ vs, ∃ b, step es a b ∧ ∃ c, step es b c ∧
      ∃ d, step es c d ∧ ∃ e, step es d e ∧
      (a<b ∧ a<c ∧ a<d ∧ a<e ∧ b<e ∧ step es a e ∧ [a,b,c,d,e].Nodup) ∧
      q = [a,b,c,d,e] := by
  simp only [cycles,List.mem_bind,neighbor]
  have aux (p : Prop) [Decidable p] (l : List α) :
      q ∈ (if p then [l] else []) ↔ p ∧ q=l := by by_cases h : p <;> simp [h]
  simp only [aux,neighbor]

theorem colors_iff (m : Bool) (t : Block) :
    t ∈ colors m ↔ (∀ e ∈ links m, t e.1 ≠ t e.2) ∧
      (∀ j, j ∉ order m → 0=t j) ∧ (∀ j ∈ order m, t j < 3) := by
  constructor
  · intro h
    obtain ⟨p,a,b⟩ := exactPath 3 (proper m) (order m) (fun _ => 0) t h
    refine ⟨?_,fun j hj => (a j hj).symm,b⟩
    simpa [proper,fixed,List.all_eq_true] using p
  · exact fun ⟨h,a,b⟩ => properComplete m t h a b

theorem cuts_iff (m : Bool) (t : Block) :
    t ∈ cuts m ↔ count (shore t) (links m) ≤ 4 ∧ t 0 = 0 ∧
      (∀ j, j ∉ order m → 0=t j) ∧ (∀ j ∈ order m, t j < 2) := by
  constructor
  · intro h
    obtain ⟨p,a,b⟩ := exactPath 2 (small m) (order m) (fun _ => 0) t h
    have hh : fixed [] (links m) = links m := List.filter_eq_self.mpr (by simp)
    simp [small,hh] at p
    exact ⟨p.2,p.1,fun j hj => (a j hj).symm,b⟩
  · exact fun ⟨h,r,a,b⟩ => cutComplete m t h r a b

theorem noRepeats (m : Bool) : (colors m).Nodup ∧ (cuts m).Nodup := by
  have nd : (order m).Nodup := by cases m <;> decide
  exact ⟨unique _ _ _ _ nd,unique _ _ _ _ nd⟩
#print axioms noRepeats
#print axioms colors_iff
#print axioms cuts_iff
#print axioms canonical
end Census
