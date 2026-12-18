import Chain
namespace Chain
-- A vertex is a block index together with the vertex label inside that block.
abbrev Vertex := Nat × Nat
-- A crossing step moves one block. Matching edges cannot be consecutive
-- in a simple cycle. The proof allows any predicate on the five colors.
structure Walk5 where
  a : Vertex
  b : Vertex
  c : Vertex
  d : Vertex
  e : Vertex
  test : Nat → Nat → Nat → Nat → Nat → Prop

def near (x y : Nat) := x ≤ y+1 ∧ y ≤ x+1
def LocalWalk (w : Walk5) :=
  let a := w.a.1
  let b := w.b.1
  let c := w.c.1
  let d := w.d.1
  let e := w.e.1
  near a b ∧ near b c ∧ near c d ∧ near d e ∧ near e a ∧
  (a=b ∨ b=c) ∧ (b=c ∨ c=d) ∧ (c=d ∨ d=e) ∧ (d=e ∨ e=a) ∧ (e=a ∨ a=b)
def lo (w : Walk5) := min w.a.1 (min w.b.1 (min w.c.1 (min w.d.1 w.e.1)))
theorem rangeTwo (w : Walk5) (h : LocalWalk w) :
    ∀ z ∈ [w.a,w.b,w.c,w.d,w.e], z.1 = lo w ∨ z.1 = lo w + 1 := by
  simp only [LocalWalk,near] at h
  have ab := h.1
  have bc := h.2.1
  have cd := h.2.2.1
  have de := h.2.2.2.1
  have ea := h.2.2.2.2.1
  obtain ⟨abc,bcd,cde,dea,eab⟩ := h.2.2.2.2.2
  have ac : near w.a.1 w.c.1 := by unfold near; omega
  have bd : near w.b.1 w.d.1 := by unfold near; omega
  have ce : near w.c.1 w.e.1 := by unfold near; omega
  have da : near w.d.1 w.a.1 := by unfold near; omega
  have eb : near w.e.1 w.b.1 := by unfold near; omega
  clear h abc bcd cde dea eab
  simp only [near] at *
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  unfold lo
  rcases hz with rfl|rfl|rfl|rfl|rfl <;> omega

def runTest (w : Walk5) (s : State) :=
  w.test (s w.a.1 w.a.2) (s w.b.1 w.b.2) (s w.c.1 w.c.2) (s w.d.1 w.d.2) (s w.e.1 w.e.2)
def encode (w : Walk5) : Pin :=
  ⟨lo w,lo w+1,fun x y => runTest w (fun i => if i=lo w then x else y)⟩

theorem preserves (s : State) (w : Walk5) (h : LocalWalk w) :
    (encode w).test (s (encode w).u) (s (encode w).v) ↔ runTest w s := by
  have f : ∀ z ∈ [w.a,w.b,w.c,w.d,w.e],
      (if z.1 = lo w then s (lo w) else s (lo w+1)) = s z.1 := by
    intro z hz
    rcases rangeTwo w h z hz with a|a <;> simp [a]
  simp only [encode,runTest]
  rw [f w.a (by simp), f w.b (by simp), f w.c (by simp), f w.d (by simp), f w.e (by simp)]

def witnessPossible (b : Nat) (ws : List Walk5) (i : Nat) (m : List Nat) :=
  ∃ s, GoodChain b s ∧ (∀ w ∈ ws, runTest w s) ∧ mark (role b i) (s i) = m

theorem pentagonBound (b : Nat) (ws : List Walk5)
    (loc : ∀ w ∈ ws, LocalWalk w)
    (viable : ∃ s, GoodChain b s ∧ ∀ w ∈ ws, runTest w s)
    (small : ∀ i, i < b → ∀ x y z,
      witnessPossible b ws i x → witnessPossible b ws i y → witnessPossible b ws i z →
      x = y ∨ x = z ∨ y = z) :
    (b+1)/2 ≤ ws.length := by
  obtain ⟨s,hs,ok⟩ := viable
  have h : respects (ws.map encode) s := by
    intro p hp
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
    exact (preserves s w (loc w hw)).mpr (ok w hw)
  have back : ∀ i m, possible b (ws.map encode) i m → witnessPossible b ws i m := by
    rintro i m ⟨t,ht,rt,mt⟩
    refine ⟨t,ht,?_,mt⟩
    intro w hw
    exact (preserves t w (loc w hw)).mp (rt _ (List.mem_map.mpr ⟨w,hw,rfl⟩))
  have k := pinLowerBound b _ s hs h (by
    intro i hi a d e ha hd he
    exact small i hi a d e (back i a ha) (back i d hd) (back i e he))
  simpa using k
#print axioms pentagonBound
end Chain
