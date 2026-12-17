import Std
namespace Loop
abbrev C := Fin 3
variable {V : Type}
def proper (E : V → V → Prop) (f : V → C) := ∀ u v, E u v → f u ≠ f v
def clauses (E : V → V → Prop) (pick : V → Bool → C) (b : V → Bool) :=
  ∀ u v, E u v → ∀ i j, pick u i = pick v j → b u ≠ i ∨ b v ≠ j
theorem encode (E : V → V → Prop) (L : V → C → Prop) (pick : V → Bool → C)
    (h : ∀ v c, L v c ↔ ∃ i, pick v i = c) :
    (∃ f, proper E f ∧ ∀ v, L v (f v)) ↔ ∃ b, clauses E pick b := by
  constructor
  · rintro ⟨f,p,l⟩
    have t := fun v => (h v _).mp (l v)
    let b := fun v => Classical.choose (t v)
    have hb : ∀ v, pick v (b v) = f v := fun v => Classical.choose_spec (t v)
    refine ⟨b, fun u v e i j eq => ?_⟩
    by_cases ui : b u = i
    · right
      intro vj
      rw [← ui, ← vj, hb, hb] at eq
      exact p u v e eq
    · exact Or.inl ui
  · rintro ⟨b,s⟩
    refine ⟨fun v => pick v (b v), ?_, fun v => (h v _).mpr ⟨b v,rfl⟩⟩
    intro u v e bad
    exact (s u v e _ _ bad).elim (fun n => n rfl) (fun n => n rfl)
theorem localSupport : ∀ a b x : C, a ≠ b → x ≠ a ∨ x ≠ b := by decide
theorem triangle : ¬ ∃ a b c : Bool, a ≠ b ∧ b ≠ c ∧ c ≠ a := by decide
theorem tight (n m : Nat) (h : 2 ≤ m) (s : m < n) : 4 + (m-2) ≤ n+1 := by omega
theorem closing (a b x : C) (ne : x ≠ b) (p : x = a ∨ x = b) : x = a :=
  p.resolve_right ne
#print axioms encode
#print axioms localSupport
#print axioms triangle
#print axioms tight
#print axioms closing
end Loop
