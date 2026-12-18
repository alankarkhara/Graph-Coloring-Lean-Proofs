import Marks
namespace Grid
open V Node Five
set_option maxHeartbeats 3000000
theorem bounds : Wide.edges.all (fun e => decide (e.1 <24 ∧ e.2<24)) = true := by decide
def fixedSize (t : Nat) (u : State) := ∀ i, i<bc t → (u.blocks i).size=24
theorem iffColor {t : Nat} {u : State} : good (layout t) u ↔ painted t u ∧ fixedSize t u := by
  constructor
  · intro h
    refine ⟨genuine h,?_⟩
    intro i hi
    have k := h.2 i hi
    simp only [Wide.ok,Bool.and_eq_true,beq_iff_eq] at k
    exact k.1.1.1
  rintro ⟨p,len⟩
  have diff (a b : V) (ha : live t a) (hb : live t b) (h : edge a b) :
      paint u.core a ≠ paint u.core b := by
    intro e
    exact p.2 (base a) (base b) ha hb h (congrArg Fin.val e)
  constructor
  · constructor
    · intro i r hi hr
      exact ⟨diff (o i r) (e i r) ⟨hi,hr⟩ ⟨by omega,hr⟩ ⟨.inl rfl,rfl⟩,
        diff (o i r) (e (i+1) r) ⟨hi,hr⟩ ⟨hi,hr⟩ ⟨.inr rfl,rfl⟩⟩
    · intro i r hi hr
      exact diff (e i r) (e i (r+1)) ⟨hi,by omega⟩ ⟨hi,hr⟩ ⟨rfl,.inl rfl⟩
    · intro i r hi hr
      exact ⟨diff (s i r) (o i r) ⟨hi,hr⟩ ⟨hi,by omega⟩ ⟨rfl,.inl rfl⟩,
        diff (s i r) (o i (r+1)) ⟨hi,hr⟩ ⟨hi,hr⟩ ⟨rfl,.inr rfl⟩⟩
  intro i hi
  simp only [Wide.ok,Bool.and_eq_true,beq_iff_eq,Array.all_eq_true,List.all_eq_true,bne_iff_ne,decide_eq_true_eq]
  refine ⟨⟨⟨len i hi,?_⟩,?_⟩,?_⟩
  · intro a
    have k := p.1 (box i a.val) ⟨hi,by rw [←len i hi]; exact a.isLt⟩
    simp only [color,getElem!_def,Array.getElem?_eq_getElem _ _ a.isLt] at k
    exact k
  · rintro ⟨a,b⟩ he
    have m := of_decide_eq_true (List.all_eq_true.mp bounds _ he)
    exact p.2 (box i a) (box i b) ⟨hi,m.1⟩ ⟨hi,m.2⟩ ⟨rfl,.inl he⟩
  · intro a ha
    have lt := List.mem_range.mp ha
    have h : a < (exterior (layout t) u.core i).length := by simpa [exterior] using lt
    have m := p.2 (box i a) (base (site t i a)) ⟨hi,by omega⟩ (realSite t i a hi lt) ⟨hi,lt,rfl⟩
    have eq : (exterior (layout t) u.core i)[a]! = (paint u.core (site t i a)).val := by
      rw [getElem!_def,List.getElem?_eq_getElem h]
      simp [exterior,layout]
    rw [eq]
    exact m
theorem linkedPinning (t : Nat) :
    (∃ u, painted t u ∧ fixedSize t u) ∧
    ∀ (pins : List (Pentagon (layout t))) (s : State),
      painted t s → fixedSize t s → narrow t pins s →
      6*(t*t)+8*t+2 ≤ pins.length ∧ 198*(t*t)+240*t+53 < 33*pins.length := by
  obtain ⟨u,h,_⟩ := existsState t
  refine ⟨⟨u,iffColor.mp h⟩,?_⟩
  intro pins s a k b
  rw [←(arithmetic t).1,←(arithmetic t).2.1]
  exact pinBound pins s (iffColor.mpr ⟨a,k⟩) b
#print axioms linkedPinning
end Grid
