import DeltaMin
namespace Grid
open Node
variable {t : Nat}
theorem monotoneTotal (f : LiveRing t → Nat) (respect : ∀ p q, SameRing p q → f p=f q)
    (l r : List (LiveRing t)) (nd : DistinctList l)
    (h : ∀ p ∈ l, ∃ q ∈ r, SameRing p q) : totalBy f l≤totalBy f r := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨n,d⟩ := List.pairwise_cons.mp nd
    obtain ⟨q,m,z⟩ := h a (by simp)
    obtain ⟨x,y,rfl⟩ := List.append_of_mem m
    have u := ih (x++y) d (by
      intro p hp
      obtain ⟨v,k,e⟩ := h p (by simp [hp])
      have ne : v≠q := by intro eq; subst v; exact n p hp (z.trans e.sym)
      exact ⟨v,by simpa [ne] using k,e⟩)
    rw [plusBy] at u ⊢
    change f a+totalBy f l≤totalBy f x+(f q+totalBy f y)
    rw [respect a q z]; omega
theorem anyInventory (ht : 0<t) (pins : Pins t) (s : State) (hs : good (layout t) s)
    (r : List (LiveRing t)) (complete : CompleteList r) :
    11*(bc t-pins.length)+(t*t-pins.length) ≤ wideCount (cap pins s) r ∧
    16*(bc t-pins.length)+3*(t*t-pins.length) ≤ delta (cap pins s) r := by
  obtain ⟨l,d,_,u,v,_⟩ := globalBounds ht pins s hs
  have e (p q : LiveRing t) (h : SameRing p q) : cap pins s p=cap pins s q :=
    Nat.le_antisymm (capLe _ _ h) (capLe _ _ h.sym)
  constructor
  · exact Nat.le_trans u (monotoneTotal _ (by intro p q h; rw [e p q h]) l r d (fun p _ => complete p))
  exact Nat.le_trans v (monotoneTotal _ (by intro p q h; rw [e p q h]) l r d (fun p _ => complete p))
def rep (c : Node → Fin 3) : State :=
  ⟨⟨fun i r => c (base (.e i r)),fun i r => c (base (.o i r)),fun i r => c (base (.s i r))⟩,
    fun i => ((List.range 24).map (fun a => (c (box i a)).val)).toArray⟩
theorem represents (t : Nat) (c : Node → Fin 3) (x : Node) (hx : liveN t x) :
    color (rep c) x=(c x).val := by
  cases x with
  | base v => cases v <;> rfl
  | box i a =>
    have h : a<((rep c).blocks i).size := by simpa [rep] using hx.2
    simp only [color,getElem!_def,Array.getElem?_eq_getElem _ _ h]
    simp [rep,Array.getElem_eq_data_getElem]
theorem encodeProper (t : Nat) (c : Node → Fin 3) :
    good (layout t) (rep c) ↔
    ∀ x y, liveN t x → liveN t y → WN t x y → c x ≠ c y := by
  rw [iffColor]
  constructor
  · intro h x y u v e z
    apply h.1.2 x y u v e
    rw [represents t c x u,represents t c y v,z]
  intro h
  refine ⟨⟨?_,?_⟩,by simp [fixedSize,rep]⟩
  · intro x hx; rw [represents t c x hx]; exact (c x).isLt
  intro x y hx hy e
  rw [represents t c x hx,represents t c y hy]
  exact fun z => h _ _ hx hy e (Fin.ext z)
#print axioms anyInventory
#print axioms encodeProper
end Grid
