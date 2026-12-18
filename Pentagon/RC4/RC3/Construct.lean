import Coloring
namespace Chain
structure Output where
  state : State
  blocks : List Block
  steps : Nat
def build (b : Nat) : Nat → Output
  | 0 => ⟨fun _ _ => 0,[],0⟩
  | n+1 =>
    let prev := build b n
    let next := pick (role b n) (leftW b prev.state n) dummy 0
    ⟨put prev.state n next,next :: prev.blocks,prev.steps+1⟩
theorem run (b n : Nat) (h : n≤b) : prefixOK b n (build b n).state := by
  induction n with
  | zero => simp [prefixOK]
  | succ n ih =>
    let s := (build b n).state
    have hs : prefixOK b n s := ih (by omega)
    have l : leftW b s n ∈ ws := by
      unfold leftW; split
      · exact dummyOK
      · exact (ports (hs.1 (n-1) (by omega))).2
    have ht := three _ _ _ (roleBound b n) l dummyOK
    simp only [triple,Bool.and_eq_true] at ht
    have hf := ht.1.1.1.1.1
    simp only [fits,Bool.and_eq_true] at hf
    change prefixOK b (n+1) (put s n (pick (role b n) (leftW b s n) dummy 0))
    constructor
    · intro i hi
      by_cases he : i=n
      · subst i; simpa [put] using hf.1.1.1
      · simpa [put,he] using hs.1 i (by omega)
    · intro j hj
      by_cases he : j+1=n
      · subst n
        have ne : role b (j+1) ≠ 0 := by unfold role; simp; split <;> decide
        simpa [ne,leftW,put] using hf.1.1.2
      simpa [put,he,show j ≠ n by omega] using hs.2 j (by omega)


theorem output (b n : Nat) :
    (build b n).steps=n ∧ (build b n).blocks.length=n ∧
    ∀ i, i<n → (build b n).blocks[n-1-i]?=some ((build b n).state i) := by
  induction n with
  | zero => simp [build]
  | succ n ih =>
    simp only [build,List.length_cons,ih.1,ih.2.1,true_and]
    intro i hi
    by_cases he : i=n
    · subst i; simp [put]
    · rw [show n+1-1-i=n-1-i+1 by omega,List.getElem?_cons_succ]
      simpa [put,he] using ih.2.2 i (by omega)
theorem algorithm (b : Nat) : Layout.Coloring b (build b b).state ∧
    (build b b).steps=b ∧ (build b b).blocks.length=b :=
  ⟨(Layout.equivalence b _).mpr (run b b (by omega)),(output b b).1,(output b b).2.1⟩
#print axioms algorithm
end Chain