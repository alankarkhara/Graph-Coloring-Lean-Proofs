import Fast
namespace Application
open Chain Layout Two
variable {E Q : Type} (g : Data Vertex E Q)
def traversal (q : Q) : Basis.Q :=
  (tail g q 0,tail g q 1,tail g q 2,tail g q 3,tail g q 4)
structure Input (b : Nat) : Prop where
  graph : ∀ e, (g.src e,g.dst e) ∈ edges b
  simple : ∀ e f, g.src e=g.src f → g.dst e=g.dst f → e=f
  covers : ∀ x y, (x,y) ∈ edges b → ∃ e, g.src e=x ∧ g.dst e=y
  pent : pentagons g
  faces : ∀ t ∈ Basis.basis b, ∃ q, traversal g q=t
theorem makesForm {b} (h : Input g b) (s : E → Bool) :
    ∃ w : Form, Linear.anti w ∧ ∀ e, w (g.src e) (g.dst e) = sign (s e) := by
  let F (x y : Vertex) := ∃ e, g.src e=x ∧ g.dst e=y
  let f (x y : Vertex) := @dite Int (F x y) (Classical.propDecidable _)
    (fun he => sign (s (Classical.choose he))) (fun _ => 0)
  refine ⟨fun a c => f a c - f c a,?_,?_⟩
  · intro a c; dsimp only; omega
  · intro e
    have yes : F (g.src e) (g.dst e) := ⟨e,rfl,rfl⟩
    have no : ¬ F (g.dst e) (g.src e) := by
      rintro ⟨u,hu,hv⟩
      have d := direction (h.graph u)
      rw [hu,hv] at d
      have := direction (h.graph e)
      omega
    have eq := h.simple _ e (Classical.choose_spec yes).1 (Classical.choose_spec yes).2
    simp [f,dif_pos yes,dif_neg no,eq]
theorem application {b} (h : Input g b) : spans g := by
  intro s hs
  obtain ⟨w,ha,hw⟩ := makesForm g h s
  have along (q : Q) (i : Pos) :
      w (tail g q i) (tail g q (next i)) = sign (oriented g s q i) := by
    rw [← (h.pent q).1 i]
    unfold tail head oriented
    cases g.rev q i
    · simp [hw]
    · have e := ha (g.src (g.arc q i)) (g.dst (g.arc q i))
      rw [hw] at e
      simp [e]; cases s (g.arc q i) <;> rfl
  have hz : Linear.zero (Basis.rows (Basis.basis b)) w := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    obtain ⟨q,rfl⟩ := h.faces t ht
    have ht0 := along q 0
    have ht1 := along q 1
    have ht2 := along q 2
    have ht3 := along q 3
    have ht4 := along q 4
    simp only [show next 0=1 by rfl,show next 1=2 by rfl,show next 2=3 by rfl,
      show next 3=4 by rfl,show next 4=0 by rfl] at ht0 ht1 ht2 ht3 ht4
    simp only [traversal,Basis.circ,ht0,ht1,ht2,ht3,ht4]
    exact hs q
  obtain ⟨p,hp⟩ := Basis.kernel ha hz
  refine ⟨p,?_⟩
  intro e
  have he := hp _ _ (soundEdge (h.graph e))
  rw [hw] at he
  omega
theorem solveChain {b n} (h : Input g b) (idx : Var E Q → Fin n)
    (qs : List Q) (es : List E) (hq : ∀ q, q ∈ qs) (he : ∀ e, e ∈ es)
    (inj : ∀ u v, idx u=idx v → u=v) :
    match Fast.run g idx qs es with
    | none => ∀ c, ¬listed g c
    | some c => listed g c ∧ Coloring b (fun i j => (c (i,j)).toNat) := by
  rw [Fast.run_eq]
  have ha := correct g idx qs es hq he inj (application g h)
  cases ht : color g idx qs es <;> rw [ht] at ha
  · exact fun c hc => ha c ((bridge g h.pent c).mpr hc)
  · rename_i c
    refine ⟨(bridge g h.pent c).mp ha.1,fun x _ => ?_,?_⟩
    · have := ha.2 x
      change (c x).toNat<3
      have := Int.toNat_of_nonneg (ha.2 x).1
      omega
    · have ne (x y : Vertex) (hex : (x,y) ∈ edges b) : (c x).toNat≠(c y).toNat := by
        obtain ⟨e,rfl,rfl⟩ := h.covers _ _ hex
        have := ha.1.1 e
        have := ha.2 (g.src e)
        have := ha.2 (g.dst e)
        have := Int.toNat_of_nonneg (ha.2 (g.src e)).1
        have := Int.toNat_of_nonneg (ha.2 (g.dst e)).1
        omega
      intro x y hy
      rcases (exactEdges b x y).mp hy with hy|hy
      · exact ne _ _ hy
      · exact Ne.symm (ne _ _ hy)
#print axioms solveChain
end Application
