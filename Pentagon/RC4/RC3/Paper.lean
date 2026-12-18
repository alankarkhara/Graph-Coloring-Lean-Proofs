import Cost
import Inventory
import BlockGeometry
import Isolation
import Neighbors
namespace Paper
open Chain Layout
def prescribe (w : Walk5) (k : Fin 5) : Walk5 :=
  {w with test := fun a c d e f => minority a c d e f=[k.val]}
theorem prescription (w : Walk5) (k : Fin 5) (s : State) :
    runTest (prescribe w k) s ↔ observed s w=[k.val] := Iff.rfl
theorem preserveCycle (b : Nat) (w : Walk5) (k : Fin 5) :
    cycle b (prescribe w k) ↔ cycle b w := Iff.rfl
theorem many (b : Nat) (hb : 2≤b) (ws : List Walk5)
    (hc : ∀ w ∈ ws, cycle b w) (hv : ∃ s, solution b ws s) :
    ∃ qs : List Walk5, qs.Pairwise (fun x y => ¬same x y) ∧ b-2*ws.length ≤ qs.length ∧
      ∀ w ∈ qs, cycle b w ∧ 3≤(support b ws w).length := by
  obtain ⟨rest,hr⟩ := inventory b
  let is := freeList b (ws.map encode)
  have sub : (is.map (witness b)).Sublist (reps b ++ rest) :=
    (List.Sublist.map _ (List.filter_sublist _)).trans (List.sublist_append_left _ _)
  have h := pinning b hb ws hc hv
  refine ⟨_,List.Pairwise.sublist sub hr.2.1,?_,?_⟩
  · rw [List.length_map]; exact h.1
  · intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    have hy := real b i (h.2.2.1 i hi).1
    have := atLeast hy (freeWide b hb ws hc hv i hi)
    unfold cost at this
    exact ⟨hy,by omega⟩
structure GraphTheorem (b : Nat) : Prop where
  order : Cut.sum (fun i => Cut.size (Cut.mid b i)) b = 30*b-12
  connected : ∀ x y, valid b x → valid b y → Reach b x y
  regular : ∀ x, valid b x → ∃ ns : List Vertex, ns.Nodup ∧ ns.length=4 ∧
    ∀ y, y ∈ ns ↔ adj b x y
  hasFive : ∃ x y z t u, [x,y,z,t,u].Nodup ∧ adj b x y ∧ adj b y z ∧ adj b z t ∧ adj b t u ∧ adj b u x
  triangleFree : ∀ x y z, adj b x y → adj b y z → adj b z x → x≠z → y≠x → z≠y → False
  squareFree : ∀ x y z t, adj b x y → adj b y z → adj b z t → adj b t x → x≠z → y≠t → False
  simpleEdges : (edges b).Nodup ∧ ∀ x y, (x,y) ∈ edges b → (y,x) ∉ edges b
  edgeSet : ∀ x y, adj b x y ↔ (x,y) ∈ edges b ∨ (y,x) ∈ edges b
  cuts : ∀ s, (cutEdges b s).length ≤ 4 → ∀ x y, valid b x → valid b y → s x ≠ s y →
    ∃ v, valid b v ∧ ∀ z, valid b z → (s z=s v ↔ z=v)
  rank : ∃ qs : List Basis.Q, qs.length=30*b-11 ∧ (∀ q ∈ qs, Basis.valid5 (adj b) q) ∧
    Linear.independent (Basis.rows qs) ∧ (∀ g ∈ Basis.rows qs, Basis.cycleSpace b g) ∧
    ∀ f, Basis.cycleSpace b f → Linear.span (Basis.rows qs) f
  width : (∀ x, valid b x → ∃ t, bag b t x) ∧
    (∀ x y, adj b x y → ∃ t, bag b t x ∧ bag b t y) ∧
    (∀ x i j k, i≤j → j≤k → bag b i x → bag b k x → bag b j x) ∧
    (∀ t x, bag b t x → slot t x < 36) ∧
    (∀ t x y, bag b t x → bag b t y → slot t x = slot t y → x=y)
  construct : Coloring b (build b b).state ∧ (build b b).steps=b ∧ (build b b).blocks.length=b
  wideBound : ∀ ws, (∀ w ∈ ws, cycle b w) → (∃ s, solution b ws s) →
    ∃ qs : List Walk5, qs.Pairwise (fun x y => ¬same x y) ∧ b-2*ws.length ≤ qs.length ∧
      ∀ w ∈ qs, cycle b w ∧ 3≤(support b ws w).length
  deficit : ∃ qs, complete b qs ∧ ∀ ws, (∀ w ∈ ws, cycle b w) → (∃ s, solution b ws s) →
      b-2*ws.length ≤ delta b ws qs ∧
      (delta b ws qs=0 → (30*b-12+71)/60 ≤ ws.length)
  multiplicity : ∀ ws, (∀ w ∈ ws, cycle b w) → (∃ s, solution b ws s) →
    ∃ f : Nat → State, (∀ t, t<3^(b-2*ws.length) → solution b ws (f t)) ∧
      ∀ t u, t<3^(b-2*ws.length) → u<3^(b-2*ws.length) →
      (∀ w, cycle b w → observed (f t) w = observed (f u) w) → t=u
theorem theoremOne (b : Nat) (hb : 2≤b) : GraphTheorem b where
  order := Layout.order b hb
  connected := fun _ _ x y => Layout.connected x y
  regular := neighbors b hb
  hasFive := hasPentagon b hb
  triangleFree := fun _ _ _ => noTri
  squareFree := fun _ _ _ _ => noQuad
  simpleEdges := ⟨noDups b,by
    intro x y h g
    have := direction h
    have := direction g
    omega⟩
  edgeSet := exactEdges b
  cuts := isolates b hb
  rank := Basis.dimension b hb
  width := width35 b
  construct := algorithm b
  wideBound := many b hb
  deficit := Layout.deficit b hb
  multiplicity := fullVectors b hb
#print axioms theoremOne
#print axioms Two.proposition
#print axioms Cost.polynomialTime
#print axioms Chain.three
#print axioms Layout.genuine
end Paper
