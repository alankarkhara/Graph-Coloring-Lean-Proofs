import Std
namespace Two
local infixl:60 " ⊕ₓ " => Bool.xor
abbrev Pos := Fin 5
def sign (b : Bool) : Int := if b then -1 else 1
def loop (s : Pos → Bool) :=
  (sign (s 0)+sign (s 1)+sign (s 2)+sign (s 3)+sign (s 4)) % 3 = 0
def pattern (a : Bool) (j i : Pos) := a ⊕ₓ decide (i=j)
theorem closes (a : Bool) (j : Pos) : loop (pattern a j) := by
  have h : ∀ x : Bool, ∀ k : Pos, decide ((sign (pattern x k 0)+sign (pattern x k 1)+
    sign (pattern x k 2)+sign (pattern x k 3)+sign (pattern x k 4)) % 3 = 0) = true := by decide
  unfold loop
  exact of_decide_eq_true (h a j)
def line (u v x : Bool) := u ⊕ₓ ((u ⊕ₓ v) && x)
theorem unary (f : Bool → Bool) (x : Bool) : line (f false) (f true) x = f x := by
  cases x <;> cases f false <;> cases f true <;> rfl
variable {V E Q : Type}
structure Data (V E Q : Type) where
  src : E → V
  dst : E → V
  arc : Q → Pos → E
  rev : Q → Pos → Bool
  pick : Q → Bool → Pos
variable (g : Data V E Q)
def oriented (s : E → Bool) (q : Q) (i : Pos) := s (g.arc q i) ⊕ₓ g.rev q i
def integrates (s : E → Bool) (c : V → Int) :=
  ∀ e, (c (g.dst e) - c (g.src e) - sign (s e)) % 3 = 0
def spans := ∀ s, (∀ q, loop (oriented g s q)) → ∃ c, integrates g s c
def respects (s : E → Bool) := ∀ q, ∃ a x, oriented g s q = pattern a (g.pick q x)
def system (s : E → Bool) (a x : Q → Bool) :=
  ∀ q i, oriented g s q i = (a q ⊕ₓ line (decide (i=g.pick q false))
      (decide (i=g.pick q true)) (x q))
theorem rows (s : E → Bool) : respects g s ↔ ∃ a x, system g s a x := by
  have hl (q : Q) (i : Pos) (x : Bool) :
      line (decide (i=g.pick q false)) (decide (i=g.pick q true)) x =
      decide (i=g.pick q x) := unary (fun t => decide (i=g.pick q t)) x
  constructor
  · intro h
    refine ⟨fun q => (h q).choose,fun q => (h q).choose_spec.choose,?_⟩
    intro q i
    rw [hl]
    exact congrFun (h q).choose_spec.choose_spec i
  · rintro ⟨a,x,h⟩ q
    refine ⟨a q,x q,funext fun i => ?_⟩
    rw [h,hl]
    rfl
theorem recover (hg : spans g) {s : E → Bool} {a x : Q → Bool} (h : system g s a x) :
    ∃ c, integrates g s c ∧ respects g s ∧ ∀ e, c (g.dst e) % 3 ≠ c (g.src e) % 3 := by
  have hr := (rows g s).mpr ⟨a,x,h⟩
  have hc (q : Q) : loop (oriented g s q) := by
    obtain ⟨u,t,he⟩ := hr q
    rw [he]
    exact closes _ _
  obtain ⟨c,hi⟩ := hg s hc
  refine ⟨c,hi,hr,fun e => ?_⟩
  have ht := hi e
  unfold sign at ht
  split at ht <;> omega
theorem reduction (hg : spans g) :
    (∃ c s, integrates g s c ∧ respects g s) ↔ ∃ s a x, system g s a x := by
  constructor
  · rintro ⟨_,s,_,h⟩
    exact ⟨s,(rows g s).mp h⟩
  · rintro ⟨s,a,x,h⟩
    obtain ⟨c,hi,hr,_⟩ := recover g hg h
    exact ⟨c,s,hi,hr⟩
#print axioms reduction
end Two
