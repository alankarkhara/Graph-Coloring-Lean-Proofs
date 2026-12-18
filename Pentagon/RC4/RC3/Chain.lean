import Contexts
namespace Chain
open Pinning
def role (b i : Nat) := if i = 0 then 0 else if i+1 = b then 2 else 1
theorem roleBound (b i : Nat) : role b i ≤ 2 := by
  unfold role
  split
  · decide
  · split <;> decide
def GoodChain (b : Nat) (s : State) : Prop :=
  (∀ i, i < b → good (role b i) (s i) = true) ∧
  (∀ i, i+1 < b → joinW (lastW (role b i) (s i)) (first (s (i+1))) = true)
def dummy : Word := [0,1,0,1,0,1]
theorem dummyOK : dummy ∈ ws := by decide
theorem ports {r : Nat} {c : Block} (h : good r c = true) :
    first c ∈ ws ∧ lastW r c ∈ ws := by
  simp only [good,Bool.and_eq_true] at h
  simpa [List.contains_iff_exists_mem_beq] using And.intro h.1.2 h.2

def leftW (b : Nat) (s : State) (i : Nat) :=
  if i = 0 then dummy else lastW (role b (i-1)) (s (i-1))
def rightW (b : Nat) (s : State) (i : Nat) :=
  if i+1 < b then first (s (i+1)) else dummy
def put (s : State) (i : Nat) (c : Block) : State := fun j => if j = i then c else s j

theorem replace {b i : Nat} {s : State} (hs : GoodChain b s) (hi : i < b)
    (c : Block) (hc : fits (role b i) (leftW b s i) (rightW b s i) c = true) :
    GoodChain b (put s i c) := by
  simp only [fits,Bool.and_eq_true] at hc
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases h : j=i
    · subst j; simpa [put] using hc.1.1.1
    · simpa [put,h] using hs.1 j hj
  · intro j hj
    by_cases h : j=i
    · subst j
      have ne : role b i ≠ 2 := by unfold role; split <;> simp [show i+1 ≠ b by omega]
      simpa [ne,rightW,hj,put] using hc.1.2
    by_cases h' : j+1=i
    · subst i
      have ne : role b (j+1) ≠ 0 := by unfold role; simp; split <;> decide
      simpa [ne,leftW,put] using hc.1.1.2
    simpa [put,h,h'] using hs.2 j hj

structure Pin where
  u : Nat
  v : Nat
  test : Block → Block → Prop

def respects (ps : List Pin) (s : State) := ∀ p ∈ ps, p.test (s p.u) (s p.v)
def hit (i : Nat) (p : Pin) := (if i = p.u then 1 else 0) + (if i = p.v then 1 else 0)
def possible (b : Nat) (ps : List Pin) (i : Nat) (m : List Nat) :=
  ∃ s, GoodChain b s ∧ respects ps s ∧ mark (role b i) (s i) = m
def narrow (b : Nat) (ps : List Pin) (i : Nat) :=
  ∀ a d e, possible b ps i a → possible b ps i d → possible b ps i e →
    a = d ∨ a = e ∨ d = e

theorem untouched {b i : Nat} {ps : List Pin} {s : State}
    (hs : GoodChain b s) (ok : respects ps s) (hi : i < b)
    (free : ∀ p ∈ ps, i ≠ p.u ∧ i ≠ p.v) : ¬ narrow b ps i := by
  have l : leftW b s i ∈ ws := by
    unfold leftW; split
    · exact dummyOK
    · exact (ports (hs.1 (i-1) (by omega))).2
  have r : rightW b s i ∈ ws := by
    unfold rightW; split
    · exact (ports (hs.1 (i+1) (by omega))).1
    · exact dummyOK
  have h := three _ _ _ (roleBound b i) l r
  simp only [triple,Bool.and_eq_true,bne_iff_ne] at h
  have realize : ∀ c, fits (role b i) (leftW b s i) (rightW b s i) c = true →
      possible b ps i (mark (role b i) c) := by
    intro c hc
    refine ⟨put s i c,replace hs hi c hc,?_,by simp [put]⟩
    intro p hp
    simpa [put,Ne.symm (free p hp).1,Ne.symm (free p hp).2] using ok p hp
  intro hn
  rcases hn _ _ _ (realize _ h.1.1.1.1.1) (realize _ h.1.1.1.1.2)
      (realize _ h.1.1.1.2) with a|a|a
  · exact h.1.1.2 a
  · exact h.1.2 a
  · exact h.2 a

theorem once (u : Nat) (xs : List Nat) (nd : xs.Nodup) :
    total (fun i => if i = u then 1 else 0) xs ≤ 1 := by
  have z : ∀ ys : List Nat, u ∉ ys → total (fun i => if i = u then 1 else 0) ys = 0 := by
    intro ys
    induction ys with
    | nil => simp [total]
    | cons a ys ih =>
      simp only [List.mem_cons,not_or]
      intro h
      simp [total,Ne.symm h.1,ih h.2]
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    rw [List.nodup_cons] at nd
    by_cases h : a=u
    · subst a; simp [total,z xs nd.1]
    · simpa [total,h] using ih nd.2

theorem noHit (i : Nat) (ps : List Pin) (zero : total (hit i) ps = 0) :
    ∀ p ∈ ps, i ≠ p.u ∧ i ≠ p.v := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    rw [total] at zero
    have both : hit i a = 0 ∧ total (hit i) ps = 0 := by omega
    intro p hp
    rcases List.mem_cons.mp hp with eq|mem
    · subst p
      have h := both.1
      simp [hit] at h
      split at h <;> split at h <;> omega
    · exact ih both.2 p mem

theorem pinLowerBound (b : Nat) (ps : List Pin) (s : State)
    (hs : GoodChain b s) (ok : respects ps s)
    (small : ∀ i, i < b → narrow b ps i) :
    (b+1)/2 ≤ ps.length := by
  have h := deficit (List.range b) ps hit (fun _ => 2) 0
  have loc : ∀ p ∈ ps, total (fun i => hit i p) (List.range b) ≤ 2 := by
    intro p _
    unfold hit
    rw [split]
    have l := once p.u _ (List.nodup_range b)
    have r := once p.v _ (List.nodup_range b)
    omega
  have zero : ∀ xs : List Nat, total (fun _ => 2 - 2) xs = 0 := by
    intro xs; induction xs <;> simp_all only [total,Nat.sub_self,Nat.zero_add]
  have k := h loc (by
    intro i hi he
    have lt := List.mem_range.mp hi
    exact False.elim (untouched hs ok lt (noHit i ps he) (small i lt))) (by simp [zero])
  rw [List.length_range] at k
  omega
#print axioms pinLowerBound

-- Construct a coloring by extending a prefix one block at a time.
def prefixOK (b n : Nat) (s : State) : Prop :=
  (∀ i, i < n → good (role b i) (s i) = true) ∧
  (∀ i, i+1 < n → joinW (lastW (role b i) (s i)) (first (s (i+1))) = true)

theorem extendPrefix (b n : Nat) (h : n ≤ b) : ∃ s, prefixOK b n s := by
  induction n with
  | zero => exact ⟨fun _ _ => 0, by simp [prefixOK]⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih (by omega)
    have l : leftW b s n ∈ ws := by
      unfold leftW; split
      · exact dummyOK
      · exact (ports (hs.1 (n-1) (by omega))).2
    have ht := three _ _ _ (roleBound b n) l dummyOK
    simp only [triple,Bool.and_eq_true] at ht
    have hf := ht.1.1.1.1.1
    simp only [fits,Bool.and_eq_true] at hf
    refine ⟨put s n (pick (role b n) (leftW b s n) dummy 0),?_,?_⟩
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

theorem colorable (b : Nat) : ∃ s, GoodChain b s := extendPrefix b b (by omega)

open Classical in
noncomputable def excess (b : Nat) (ps : List Pin) (i : Nat) :=
  if narrow b ps i then 0 else 1

theorem manyWide (b : Nat) (ps : List Pin) (s : State)
    (hs : GoodChain b s) (ok : respects ps s) :
    b - 2*ps.length ≤ total (excess b ps) (List.range b) := by
  have loc : ∀ p ∈ ps, total (fun i => hit i p) (List.range b) ≤ 2 := by
    intro p _
    unfold hit
    rw [split]
    have l := once p.u _ (List.nodup_range b)
    have r := once p.v _ (List.nodup_range b)
    omega
  have h := cover (List.range b) (fun i => total (hit i) ps) (excess b ps) (by
    intro i hi zero
    have t := untouched hs ok (List.mem_range.mp hi) (noHit i ps zero)
    simp [excess,t])
  rw [transpose (List.range b) ps hit,List.length_range] at h
  have j := count ps (fun p => total (fun i => hit i p) (List.range b)) 2 loc
  omega
#print axioms colorable
#print axioms manyWide
end Chain
