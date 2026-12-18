import Channels
import Boundary7
namespace Grid
open Node V
set_option maxHeartbeats 4000000
def near (i j : Nat) := (i,j) ∈ Wide.edges ∨ (j,i) ∈ Wide.edges
instance (i j : Nat) : Decidable (near i j) := by unfold near; infer_instance
def secure (f : Nat → Nat) :=
  (List.range 6).all fun a => (List.range 6).all fun b =>
  decide (a=b ∨ ((f a=f b → ¬near a b ∧
    (List.range 24).all (fun k => decide (¬(near a k ∧ near k b)))=true) ∧
    (f a ≤ f b+1 → f b ≤ f a+1 → ¬near a b)))
theorem checks : secure (fun a => 2*(a%3)) = true ∧ secure off=true ∧ secure doubled=true := by native_decide
def Apart (v w : V) (a b : Nat) :=
  (v=w → ¬near a b ∧ ∀ k, k<24 → ¬(near a k ∧ near k b)) ∧ (edge v w → ¬near a b)
theorem safe {f : Nat → Nat} (hf : secure f=true) {a b : Nat}
    (ha : a<6) (hb : b<6) (ne : a≠b) {v w : V}
    (same : v=w → f a=f b) (adj : edge v w → f a ≤ f b+1 ∧ f b ≤ f a+1) : Apart v w a b := by
  have p := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hf _ (List.mem_range.mpr ha)) _ (List.mem_range.mpr hb))
  obtain ⟨p,q⟩ := p.resolve_left ne
  exact ⟨fun e => ⟨(p (same e)).1,fun k hk => of_decide_eq_true (List.all_eq_true.mp (p (same e)).2 _ (List.mem_range.mpr hk))⟩,
     fun e => q (adj e).1 (adj e).2⟩
theorem horGap {r x y : Nat} (h : edge (hor r x) (hor r y)) : x≤y+1 ∧ y≤x+1 := by
  unfold hor at h
  split at h <;> split at h <;> simp [edge] at h <;> omega
theorem rimApart (t k a b : Nat) (hk : k<4*t+2) (ha : a<6) (hb : b<6) (ne : a≠b) :
    Apart (rimEnd t k a) (rimEnd t k b) a b := by
  have l : side t k ≤ 2*t := by unfold side; split <;> omega
  have m (j : Nat) (hj : j<6) : off j ≤5 ∧ doubled j ≤ 4 := by
    have q : (List.range 6).all (fun i => decide (off i≤5 ∧ doubled i≤4)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp q _ (List.mem_range.mpr hj))
  have := m a ha
  have := m b hb
  dsimp only [rimEnd]
  split
  · by_cases z : side t k=0 <;> simp only [z,if_true,if_false]
    · apply safe checks.2.2 ha hb ne
      · intro e; have := (horizEq.mp e).1; split at this <;> omega
      · intro e; have := horGap e; split at this <;> omega
    · apply safe checks.2.1 ha hb ne
      · intro e; have := (horizEq.mp e).1; split at this <;> omega
      · intro e; have := horGap e; split at this <;> omega
  · apply safe checks.2.1 ha hb ne
    · intro e; have := (V.e.inj e).2; split at this <;> omega
    · intro e; simp only [edge] at e; split at e <;> omega
theorem siteApart {t i a b : Nat} (hi : i<bc t) (ha : a<6) (hb : b<6) (ne : a≠b) :
    Apart (site t i a) (site t i b) a b := by
  unfold site
  split
  · apply safe checks.1 ha hb ne
    · intro e; have := (V.s.inj e).2; omega
    · simp [edge]
  · exact rimApart _ _ _ _ (by unfold bc at hi; omega) ha hb ne
def neighbors (i : Nat) := Red.adj i
def internal := Red.labels.all fun a => (neighbors a).all fun b =>
    (neighbors b).all fun c => decide (a=c) ||
      (!Red.near c a && (neighbors c).all fun d => b==d || !Red.near d a)
theorem clean : internal=true := by native_decide
theorem nearAdj {i j : Nat} (hi : i<24) (hj : j<24) (e : near i j) : j ∈ neighbors i := by
  rw [neighbors,eq_of_beq (List.all_eq_true.mp Red.exactAdj _ (List.mem_range.mpr hi))]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hj,by simpa [Red.near,List.contains_iff_exists_mem_beq] using e⟩
theorem boxSafe {a b c : Nat} (ha : a<24) (hb : b<24) (hc : c<24) (ab : near a b) (bc : near b c) (ne : a≠c) :
    ¬near c a ∧ ∀ d, d<24 → near c d → b≠d → ¬near d a := by
  have k := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp clean a
    (List.mem_range.mpr ha)) b (nearAdj ha hb ab)) c (nearAdj hb hc bc)
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at k
  obtain ⟨l,r⟩ := k.resolve_left ne
  constructor
  · simpa [near,Red.near,List.contains_iff_exists_mem_beq] using l
  · intro d hd cd n
    simpa [near,Red.near,List.contains_iff_exists_mem_beq] using (r d (nearAdj hc hd cd)).resolve_left n
end Grid
