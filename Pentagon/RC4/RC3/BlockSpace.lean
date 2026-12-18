import Dimension
namespace Basis
open Linear Layout Chain Cut Rank
def localEdge (m : Bool) (x y : Vertex) :=
  x.1=0 ∧ y.1=0 ∧ Internal m x.2 y.2
def localSpace (m : Bool) (f : Row) := linear f ∧
  (∀ u v, anti u → anti v → (∀ x y, localEdge m x y → (u x y - v x y)%3=0) →
    (f u-f v)%3=0) ∧ ∀ p, f (grad p)%3=0
theorem localRow {m q} (h : valid5 (localEdge m) q) : localSpace m (circ q) := by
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
theorem blockDimension (m : Bool) :
    ∃ qs : List Q, qs.length=(if m then 25 else 22) ∧
      (∀ q ∈ qs, valid5 (localEdge m) q) ∧ independent (rows qs) ∧
      (∀ g ∈ rows qs, localSpace m g) ∧ ∀ f, localSpace m f → span (rows qs) f := by
  let qs := (localList m).map (lift5 (inside 0))
  have hv (q) (hq : q ∈ qs) : valid5 (localEdge m) q := by
    obtain ⟨⟨a,c,d,e,f⟩,h,rfl⟩ := List.mem_map.mp hq
    obtain ⟨x,y,z,u,v,hn⟩ := localValid _ _ h
    exact ⟨⟨rfl,rfl,x⟩,⟨rfl,rfl,y⟩,⟨rfl,rfl,z⟩,⟨rfl,rfl,u⟩,⟨rfl,rfl,v⟩,
      by simpa [lift5,inside] using hn⟩
  have all (g) (h : g ∈ rows qs) : localSpace m g := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact localRow (hv q hq)
  have ind : independent (rows qs) := by
    simpa [qs] using extend (i:=0) (tail:=[]) (localTri m) (by trivial) (by simp)
  refine ⟨qs,by cases m <;> rfl,hv,ind,all,?_⟩
  intro f hf
  apply separate (fun g h => (all g h).1) ind f hf.1
  intro w ha hz
  have h : selected m (localW w 0) := by
    rintro ⟨a,c,d,e,k⟩ ht
    exact hz _ (List.mem_map.mpr ⟨lift5 (inside 0) (a,c,d,e,k),
      List.mem_map.mpr ⟨_,ht,rfl⟩,rfl⟩)
  have antiW : Anti (localW w 0) := fun a c => ha (0,a) (0,c)
  have ex : ∃ p, allEdges (localW w 0) p (links m) := by
    cases m
    · exact integrate_false _ antiW h
    · exact integrate_true _ antiW h
  obtain ⟨p,hp⟩ := ex
  let P : Vertex → Int := fun x => p x.2
  have hg : anti (grad P) := by intro x y; unfold grad; omega
  have fit : ∀ x y, localEdge m x y → (w x y - grad P x y)%3=0 := by
    rintro ⟨i,u⟩ ⟨j,v⟩ ⟨hi,hj,he⟩
    change i=0 at hi
    change j=0 at hj
    subst i j
    rcases he with he|he
    · exact useEdges hp u v he
    · exact backward antiW (useEdges hp v u he)
  have := hf.2.1 w _ ha hg fit
  have := hf.2.2 P
  omega
#print axioms blockDimension
end Basis
