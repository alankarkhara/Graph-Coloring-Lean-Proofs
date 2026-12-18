import Kernel
namespace Basis
open Linear Layout Chain
-- A linear edge chain is represented by its pairing with arbitrary antisymmetric
-- test forms. Boundary zero means it kills every potential difference.
def grad (p : Vertex → Int) : Form := fun x y => p y - p x
def cycleSpace (b : Nat) (f : Row) := linear f ∧
  (∀ u v, anti u → anti v → (∀ x y, adj b x y → (u x y - v x y)%3=0) →
    (f u-f v)%3=0) ∧ ∀ p, f (grad p)%3=0
theorem pentagonRow {b q} (h : valid5 (adj b) q) : cycleSpace b (circ q) := by
  obtain ⟨a,c,d,e,f⟩ := q
  obtain ⟨ac,cd,de,ef,fa,_⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro u v; simp only [circ,plus,minus]; constructor <;> omega
  · intro u v _ _ hh
    have := hh _ _ ac
    have := hh _ _ cd
    have := hh _ _ de
    have := hh _ _ ef
    have := hh _ _ fa
    simp only [circ]; omega
  · intro p; simp only [circ,grad]; omega
theorem dimension (b : Nat) (hb : 2≤b) :
    ∃ qs : List Q, qs.length=30*b-11 ∧ (∀ q ∈ qs, valid5 (adj b) q) ∧
    independent (rows qs) ∧ (∀ g ∈ rows qs, cycleSpace b g) ∧
    ∀ f, cycleSpace b f → span (rows qs) f := by
  have all (g) (h : g ∈ rows (basis b)) : cycleSpace b g := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact pentagonRow (valid b q hq)
  have ind : independent (rows (basis b)) := seamInd b (b-1)
  refine ⟨basis b,by simpa [rows] using basisSize b hb,valid b,ind,all,?_⟩
  intro f hf
  apply separate (fun g h => (all g h).1) ind f hf.1
  intro w ha hz
  obtain ⟨p,hp⟩ := kernel ha hz
  have hg : anti (grad p) := by intro x y; unfold grad; omega
  have := hf.2.1 w (grad p) ha hg hp
  have := hf.2.2 p
  omega
#print axioms dimension
end Basis
