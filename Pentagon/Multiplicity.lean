import Chain
namespace Chain
open Pinning
def freeList (b : Nat) (ps : List Pin) :=
  (List.range b).filter fun i => decide (total (hit i) ps = 0)
theorem freeCount (b : Nat) (ps : List Pin) :
    b - 2*ps.length ≤ (freeList b ps).length := by
  let free := fun i => if total (hit i) ps = 0 then 1 else 0
  have h := cover (List.range b) (fun i => total (hit i) ps) free (by
    intro i _ hi
    simp [free,hi])
  have loc : ∀ p ∈ ps, total (fun i => hit i p) (List.range b) ≤ 2 := by
    intro p _
    unfold hit
    rw [split]
    have l := once p.u _ (List.nodup_range b)
    have r := once p.v _ (List.nodup_range b)
    omega
  have eq : ∀ is : List Nat, total free is =
      (is.filter fun i => decide (total (hit i) ps = 0)).length := by
    intro is
    induction is with
    | nil => simp [total]
    | cons i is ih =>
      by_cases a : total (hit i) ps = 0 <;>
        simp [List.filter, total, ih, free, a, Nat.add_comm]
  rw [transpose (List.range b) ps hit,List.length_range,eq] at h
  have j := count ps (fun p => total (fun i => hit i p) (List.range b)) 2 loc
  unfold freeList
  omega

def signatures (is : List Nat) (b : Nat) (s : State) :=
  is.map (fun i => mark (role b i) (s i))
def family (b : Nat) (ps : List Pin) (is : List Nat) (n : Nat) :=
  ∃ f : Nat → State, (∀ t, t<n → GoodChain b (f t) ∧ respects ps (f t)) ∧
    ∀ t u, t<n → u<n → signatures is b (f t) = signatures is b (f u) → t=u

def freeze (b i : Nat) (m : List Nat) : Pin :=
  ⟨i,i,fun c _ => mark (role b i) c = m⟩

theorem branchCount (b : Nat) (is : List Nat) (nd : is.Nodup)
    (ps : List Pin) (s : State)
    (hs : GoodChain b s) (ok : respects ps s)
    (free : ∀ i ∈ is, i < b ∧ ∀ p ∈ ps, i ≠ p.u ∧ i ≠ p.v) :
    family b ps is (3^is.length) := by
  induction is generalizing ps s with
  | nil =>
    refine ⟨fun _ => s, fun _ _ => ⟨hs,ok⟩, ?_⟩
    intro t u ht hu _
    simp at ht hu
    omega
  | cons i is ih =>
    have fi := free i (by simp)
    have h := untouched hs ok fi.1 fi.2
    unfold narrow at h
    simp only [Classical.not_forall, Classical.not_imp] at h
    obtain ⟨x,y,z,hx,hy,hz,ne⟩ := h
    let m := fun a : Nat => if a=0 then x else if a=1 then y else z
    have mInj : ∀ a d, a<3 → d<3 → m a = m d → a=d := by
      intro a d ha hd he
      have aa : a=0 ∨ a=1 ∨ a=2 := by omega
      have dd : d=0 ∨ d=1 ∨ d=2 := by omega
      simp only [not_or] at ne
      rcases aa with rfl|rfl|rfl <;> rcases dd with rfl|rfl|rfl <;>
        simp [m,ne.1,ne.2.1,ne.2.2,Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2] at he ⊢
    have sub : ∀ a : Nat, family b (freeze b i (m a) :: ps) is (3^is.length) := by
      intro a
      have ha : possible b ps i (m a) := by
        dsimp only [m]; split
        · exact hx
        · split
          · exact hy
          · exact hz
      obtain ⟨c,hc,rc,mc⟩ := ha
      apply ih (List.nodup_cons.mp nd).2 _ c hc
      · intro p hp
        rcases List.mem_cons.mp hp with e|e
        · subst p; exact mc
        · exact rc p e
      · intro j hj
        have fj := free j (List.mem_cons_of_mem _ hj)
        refine ⟨fj.1,?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with e|e
        · subst p
          have jn : j ≠ i := by
            intro he
            subst j
            exact (List.nodup_cons.mp nd).1 hj
          exact ⟨jn,jn⟩
        · exact fj.2 p e
    unfold family at sub
    let f := fun a => Classical.choose (sub a)
    have spec := fun a => Classical.choose_spec (sub a)
    rw [List.length_cons,Nat.pow_succ]
    refine ⟨fun t => f (t%3) (t/3),?_,?_⟩
    · intro t ht
      have g := (spec (t%3)).1 (t/3) (by omega)
      exact ⟨g.1,fun p hp => g.2 p (List.mem_cons_of_mem _ hp)⟩
    · intro t u ht hu eq
      simp only [signatures,List.map_cons,List.cons.injEq] at eq
      have top : ∀ j, j < 3^is.length*3 →
          mark (role b i) (f (j%3) (j/3) i) = m (j%3) := by
        intro j hj
        exact ((spec (j%3)).1 (j/3) (by omega)).2 (freeze b i (m (j%3))) (by simp)
      have same := mInj (t%3) (u%3) (by omega) (by omega)
        ((top t ht).symm.trans (eq.1.trans (top u hu)))
      have tail := eq.2
      rw [same] at tail
      have div := (spec (u%3)).2 (t/3) (u/3) (by omega) (by omega) tail
      omega

theorem distinctFilter (p : Nat → Bool) (xs : List Nat) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at h
    rw [List.filter]
    split
    · exact List.nodup_cons.mpr ⟨fun ha => h.1 (List.mem_filter.mp ha).1,ih h.2⟩
    · exact ih h.2

theorem multiplicity (b : Nat) (ps : List Pin) (s : State)
    (hs : GoodChain b s) (ok : respects ps s) :
    family b ps (freeList b ps) (3^(b-2*ps.length)) := by
  have nd : (freeList b ps).Nodup := distinctFilter _ _ (List.nodup_range b)
  have sol := branchCount b _ nd ps s hs ok (by
    intro i hi
    have h := List.mem_filter.mp hi
    exact ⟨List.mem_range.mp h.1,noHit i ps (of_decide_eq_true h.2)⟩)
  obtain ⟨f,h,g⟩ := sol
  have le := Nat.pow_le_pow_right (by decide : 3>0) (freeCount b ps)
  exact ⟨f,fun t ht => h t (Nat.lt_of_lt_of_le ht le),
    fun t u ht hu => g t u (Nat.lt_of_lt_of_le ht le) (Nat.lt_of_lt_of_le hu le)⟩
#print axioms multiplicity
end Chain
