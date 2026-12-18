import Compile
namespace Two
variable {V E Q : Type} [DecidableEq V] (g : Data V E Q) (s : E → Bool)
abbrev State (V : Type) := V → V × Int
def merge (z : State V) (e : E) : State V :=
  let a := z (g.src e)
  let b := z (g.dst e)
  let shift := a.2 + sign (s e) - b.2
  fun v =>
    let old := z v
    if old.1=b.1 then (a.1,(old.2+shift)%3) else old
def unionAll : List E → State V
  | [] => fun x => (x,0)
  | e::es => merge g s (unionAll es) e
def consistent (z : State V) (c : V → Int) :=
  ∀ x y, (z x).1=(z y).1 → ((z x).2-c x-((z y).2-c y))%3=0
theorem step {z : State V} {c : V → Int} (h : consistent z c) (hi : integrates g s c)
    (e : E) : consistent (merge g s z e) c := by
  intro x y
  have he := hi e
  simp only [merge]
  split <;> split
  · rename_i hx hy
    have := h x y (hx.trans hy.symm)
    intro; omega
  · rename_i hx _
    intro heq
    have := h x _ hx
    have := h _ y heq
    omega
  · rename_i _ hy
    intro heq
    have := h y _ hy
    have := h x _ heq
    omega
  · exact h x y
theorem component (es : List E) (e : E) (h : e ∈ es) :
    (unionAll g s es (g.src e)).1=(unionAll g s es (g.dst e)).1 := by
  induction es with
  | nil => contradiction
  | cons f es ih =>
    rw [unionAll]
    rcases List.mem_cons.mp h with rfl|ht
    · simp only [merge,if_true]; split <;> rfl
    · have hh := ih ht
      simp only [merge,hh]
      split <;> first | rfl | exact hh
def paint (es : List E) (x : V) := (unionAll g s es x).2%3
theorem integratesPaint (es : List E) (all : ∀ e, e ∈ es) (hex : ∃ c, integrates g s c) :
    integrates g s (paint g s es) := by
  obtain ⟨c,hc⟩ := hex
  have ok (xs : List E) : consistent (unionAll g s xs) c := by
    induction xs with
    | nil => intro x y h; change x=y at h; subst y; simp
    | cons f xs ih => exact step g s ih hc f
  intro e
  have := ok es _ _ (component g s es e (all e))
  have := hc e
  unfold paint
  omega
def proper (c : V → Int) := ∀ e, c (g.dst e)%3 ≠ c (g.src e)%3
def changeSign (c : V → Int) (e : E) :=
  decide ((c (g.dst e)-c (g.src e))%3=2)
omit [DecidableEq V] in
theorem convert (c : V → Int) : proper g c ↔ integrates g (changeSign g c) c := by
  constructor
  · intro h e
    have := h e
    unfold sign changeSign
    simp only [decide_eq_true_eq]
    split <;> omega
  · intro h e
    have := h e
    unfold sign at this
    split at this <;> omega
omit [DecidableEq V] in
theorem unique {c : V → Int} (h : integrates g s c) : changeSign g c=s := by
  funext e
  have := h e
  unfold sign at this
  cases he : s e <;> simp [he,changeSign] at * <;> omega
def acceptable (c : V → Int) := proper g c ∧ respects g (changeSign g c)
variable {n : Nat} (idx : Var E Q → Fin n)
def color (qs : List Q) (es : List E) :=
  (Binary.solve n (matrix g idx qs)).map fun x =>
    let z := unionAll g (fun e => readBit idx x (.inl e)) es
    fun v => (z v).2%3
theorem correct (qs : List Q) (es : List E) (hq : ∀ q, q ∈ qs) (he : ∀ e, e ∈ es)
    (inj : ∀ u v, idx u=idx v → u=v) (hg : spans g) :
    match color g idx qs es with
    | none => ∀ c, ¬acceptable g c
    | some c => acceptable g c ∧ ∀ x, 0≤c x ∧ c x<3 := by
  have h := Binary.verified n (matrix g idx qs)
  have ht := decideLists g idx qs hq inj hg
  unfold color
  cases hh : Binary.solve n (matrix g idx qs) with
  | none =>
    rw [hh] at ht
    intro c hc
    exact Bool.false_ne_true (ht.mp ⟨c,_,(convert g c).mp hc.1,hc.2⟩)
  | some x =>
    rw [hh] at h
    have hr := (compiles g idx qs hq x).mp h
    obtain ⟨c,hc,ha,_⟩ := recover g hg hr
    have hp := integratesPaint g _ es he ⟨c,hc⟩
    have hu := unique g _ hp
    refine ⟨⟨(convert g _).mpr ?_,?_⟩,?_⟩
    · exact (congrArg (fun t => integrates g t (paint g (fun e => readBit idx x (.inl e)) es)) hu).mpr hp
    · exact (congrArg (fun t => respects g t) hu).mpr ha
    · intro v; dsimp; constructor <;> omega
#print axioms correct
end Two
