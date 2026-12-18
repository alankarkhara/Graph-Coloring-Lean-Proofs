import RankBase
namespace Layout
open Chain Cut
def valid (b : Nat) (x : Vertex) := x.1 < b ∧ x.2 < size (mid b x.1)
def adj (b : Nat) (x y : Vertex) :=
  valid b x ∧ valid b y ∧ ((x.1=y.1 ∧ Rank.Internal (mid b x.1) x.2 y.2) ∨ cross x y ∨ cross y x)
def bag (b t : Nat) (x : Vertex) :=
  valid b x ∧ t<b ∧ (x.1=t ∨ x.1+1=t ∧ start x.1 ≤ x.2 ∧ x.2 < start x.1+6)
def slot (t : Nat) (x : Vertex) :=
  if x.1=t then x.2 else 30+(x.2-start x.1)
theorem join {b : Nat} {x y : Vertex} (hx : valid b x) (hy : valid b y) (h : cross x y) :
    bag b y.1 x ∧ bag b y.1 y := by
  obtain ⟨j,hj,hx',hy',_⟩ := h
  change x.2 = start x.1 + j at hx'
  exact ⟨⟨hx,hy.1,Or.inr ⟨hy'.symm,by omega,by omega⟩⟩,hy,hy.1,Or.inl rfl⟩
theorem width35 (b : Nat) :
    (∀ x, valid b x → ∃ t, bag b t x) ∧
    (∀ x y, adj b x y → ∃ t, bag b t x ∧ bag b t y) ∧
    (∀ x i j k, i≤j → j≤k → bag b i x → bag b k x → bag b j x) ∧
    (∀ t x, bag b t x → slot t x < 36) ∧
    (∀ t x y, bag b t x → bag b t y → slot t x = slot t y → x=y) := by
  have bound (x : Vertex) (h : valid b x) : x.2<30 := by
    have hs := h.2
    unfold size at hs
    split at hs <;> omega
  refine ⟨fun x hx => ⟨_,hx,hx.1,Or.inl rfl⟩,?_,?_,?_,?_⟩
  · rintro x y ⟨hx,hy,h|h|h⟩
    · exact ⟨_,⟨hx,hx.1,Or.inl rfl⟩,hy,hx.1,Or.inl h.1.symm⟩
    · exact ⟨_,join hx hy h⟩
    · exact ⟨_,(join hy hx h).symm⟩
  · rintro x i j k hij hjk ⟨hx,_,hi⟩ ⟨_,hk,hk'⟩
    exact ⟨hx,by omega,by omega⟩
  · rintro t x ⟨hx,_,h⟩
    have := bound x hx
    unfold slot
    split <;> omega
  · rintro t x y ⟨hx,_,h⟩ ⟨hy,_,g⟩ he
    have bx := bound x hx
    have by' := bound y hy
    unfold slot at he
    have heq : x.1=y.1 := by split at he <;> split at he <;> omega
    rw [heq] at h he
    exact Prod.ext heq (by split at he <;> omega)
#print axioms width35
end Layout
