import LabelCost
namespace Grid
open Matrix7
structure LinkedResult (t : Nat) : Prop where
  geometryChecked : Geometry t
  orderChecked : (vertices t).length=198*(t*t)+240*t+53
  blocksChecked : bc t=6*(t*t)+8*t+2
  widthChecked : ∃ tw pw, Minimum (hasWidth t) tw ∧ Minimum (hasPathWidth t) pw ∧
    6*t≤tw ∧ tw≤pw
  rankChecked : ∃ l : List (LiveRing t), l.length=(vertices t).length+1 ∧
    Matrix7.independent (l.map circ) ∧ (∀ f ∈ l.map circ, cycle t f) ∧
    ∀ f, cycle t f → span (l.map circ) f
  pinChecked : ∃ m k, Minimum (linkedEnough t) m ∧ Minimum (coreEnough t) k ∧
    bc t≤m ∧ (vertices t).length<33*bc t ∧ t*t≤k ∧
    m≤(vertices t).length*256 ∧ k≤(vertices t).length*256
  cutsChecked : ∀ b : Node → Bool, ∃ c : Cut.Edges, c.Nodup ∧
    (∀ x ∈ c, reverseArc x ∉ c) ∧ Cut.Covers t b c ∧
    (c.length≤4 → (∀ w : Bool, ∃ x, liveN t x ∧ b x=w) →
      c.length=4 ∧ ∃ w : Bool, ∃ a : Node, liveN t a ∧ ∀ x, liveN t x → (b x=w ↔ x=a))
  colorChecked : painted t (labelState t) ∧ fixedSize t (labelState t) ∧
    labelWork t ≤ 33*(vertices t).length
  countChecked : ∀ (ps : List (LiveRing t)) (s : State), good (layout t) s →
    ∃ l : List (LiveRing t), DistinctList l ∧ CompleteList l ∧
      11*(bc t-ps.length)+(t*t-ps.length) ≤ wideCount (cap (ps.map Subtype.val) s) l ∧
      16*(bc t-ps.length)+3*(t*t-ps.length) ≤ delta (cap (ps.map Subtype.val) s) l ∧
      ∃ us : List State, (∀ u ∈ us, painted t u ∧ fixedSize t u ∧ agreesOn t (ps.map Subtype.val) s u) ∧
        (us.map (signatureOn l)).Nodup ∧ 5^(t*t-ps.length+(bc t-ps.length)) ≤ us.length
theorem theoremEight (t : Nat) (ht : 0<t) : LinkedResult t := by
  obtain ⟨a,b,_c,_⟩ := arithmetic t
  refine ⟨geometry t ht,(geometry t ht).order,a,widths t,dimension t ht,?_,
    Cut.cutCertificate t ht,labelColoring t,?_⟩
  · obtain ⟨m,k,u,v,d,_,e,f,g⟩ := bothMinima ht
    exact ⟨m,k,u,v,d,by rw [order]; omega,e,f,g⟩
  intro ps s h
  simpa only [List.length_map] using globalBounds ht (ps.map Subtype.val) s h
#print axioms theoremEight
end Grid
