import Incidence
namespace Two
variable {V E Q : Type} (g : Data V E Q)
def tail (q : Q) (i : Pos) :=
  if g.rev q i then g.dst (g.arc q i) else g.src (g.arc q i)
def head (q : Q) (i : Pos) :=
  if g.rev q i then g.src (g.arc q i) else g.dst (g.arc q i)
def next (i : Pos) : Pos := ⟨(i.val+1)%5,by omega⟩
def pentagons :=
  ∀ q, (∀ i, head g q i=tail g q (next i)) ∧
    ∀ i j, tail g q i=tail g q j → i=j
def listed (c : V → Int) :=
  proper g c ∧ ∀ q, ∃ x : Bool, ∀ i j : Pos,
    ((c (tail g q (next i))-c (tail g q i)) %3 =
     (c (tail g q (next j))-c (tail g q j)) %3) ↔ (i=g.pick q x ↔ j=g.pick q x)
theorem signAt (hg : pentagons g) (c : V → Int) (hc : proper g c) (q : Q) (i : Pos) :
    (c (tail g q (next i))-c (tail g q i))%3 =
      sign (oriented g (changeSign g c) q i)%3 := by
  rw [← (hg q).1 i]
  have h := (convert g c).mp hc (g.arc q i)
  simp only [head,tail,oriented]
  cases g.rev q i <;> cases he : changeSign g c (g.arc q i) <;>
    simp [he,sign] at * <;> omega
theorem classifies (s : Pos → Bool) (k : Pos) :
    (∃ a, s=pattern a k) ↔ ∀ i j, s i=s j ↔ (i=k ↔ j=k) := by
  constructor
  · rintro ⟨a,rfl⟩ i j
    by_cases hi : i=k <;> by_cases hj : j=k <;> cases a <;> simp [pattern,hi,hj]
  · intro h
    refine ⟨!(s k),funext fun i => ?_⟩
    by_cases hi : i=k
    · subst i; cases he : s k <;> simp [pattern,he]
    · have ne : s i≠s k := by simpa [hi] using (h i k)
      cases he : s k <;> cases hf : s i <;> simp_all [pattern]
theorem bridge (hg : pentagons g) (c : V → Int) : acceptable g c ↔ listed g c := by
  unfold acceptable listed
  apply and_congr_right
  intro hc
  have eq (a b : Bool) : (sign a%3=sign b%3) ↔ a=b := by cases a <;> cases b <;> decide
  simp only [signAt g hg c hc,eq]
  constructor
  · intro h q
    obtain ⟨a,x,he⟩ := h q
    exact ⟨x,(classifies _ _).mp ⟨a,he⟩⟩
  · intro h q
    obtain ⟨x,he⟩ := h q
    obtain ⟨a,ha⟩ := (classifies _ _).mpr he
    exact ⟨a,x,ha⟩
theorem proposition [DecidableEq V] {n : Nat} (idx : Var E Q → Fin n)
    (qs : List Q) (es : List E) (hq : ∀ q, q ∈ qs) (he : ∀ e, e ∈ es)
    (inj : ∀ u v, idx u=idx v → u=v) (hp : primal g) (hg : pentagons g) :
    match color g idx qs es with
    | none => ∀ c, ¬listed g c
    | some c => listed g c ∧ ∀ x, 0≤c x ∧ c x<3 := by
  have h := correct g idx qs es hq he inj (fromPrimal g es he hp)
  cases ht : color g idx qs es <;> rw [ht] at h
  · exact fun c hc => h c ((bridge g hg c).mpr hc)
  · exact ⟨(bridge g hg _).mp h.1,h.2⟩
#print axioms proposition
end Two
