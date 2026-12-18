import Witness7
namespace Grid
open V Node Five
set_option maxHeartbeats 2500000
def liveN (t : Nat) : Node → Prop
| .base v => live t v
| .box i a => i<bc t ∧ a<24
def painted (t : Nat) (s : State) :=
  (∀ v, liveN t v → color s v < 3) ∧
  ∀ v w, liveN t v → liveN t w → wire (layout t) v w → color s v ≠ color s w
theorem seamColor (t : Nat) (u : State) (hs : good (layout t) u) (v : V) (i a : Nat)
    (h : joinAt (layout t) v i a) : (u.blocks i)[a]! ≠ (paint u.core v).val := by
  have k := hs.2 i h.1
  simp only [Wide.ok,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at k
  have m := k.2 a (List.mem_range.mpr h.2.1)
  have eq : (exterior (layout t) u.core i)[a]! = (paint u.core v).val := by
    have lt : a<(exterior (layout t) u.core i).length := by simpa [exterior] using h.2.1
    rw [getElem!_def,List.getElem?_eq_getElem lt]
    simp [exterior,h.2.2]
  rwa [eq] at m
theorem genuine {t : Nat} {s : State} (hs : good (layout t) s) : painted t s := by
  constructor
  · intro v hv
    cases v with
    | base x => exact Fin.isLt _
    | box i a =>
      obtain ⟨hi,ha⟩ := hv
      have k := hs.2 i hi
      simp only [Wide.ok,Bool.and_eq_true,beq_iff_eq,Array.all_eq_true,decide_eq_true_eq] at k
      have lt : a<(s.blocks i).size := by rw [k.1.1.1]; exact ha
      have n := k.1.1.2 ⟨a,lt⟩
      simp only [color,getElem!_def,Array.getElem?_eq_getElem _ _ lt]
      exact n
  intro v w hv hw z
  cases v with
  | base v =>
    cases w with
    | base w => exact fun e => edges hs.1 v w hv hw z (Fin.ext e)
    | box i a => exact Ne.symm (seamColor _ _ hs _ _ _ z)
  | box i a =>
    cases w with
    | base w => exact seamColor _ _ hs _ _ _ z
    | box j r =>
      obtain ⟨rfl,k⟩ := z
      have p := hs.2 i hv.1
      simp only [Wide.ok,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at p
      rcases k with k|k
      · exact p.1.2 _ k
      · exact Ne.symm (p.1.2 _ k)
def basePaint : Paint := ⟨fun _ r => ⟨r%2,by omega⟩,fun _ r => ⟨(r+1)%2,by omega⟩,fun _ _ => 2⟩
theorem baseProper (t : Nat) : Proper t basePaint := by
  constructor <;> intro i r _hi _hr <;> simp [basePaint,Fin.ext_iff] <;> omega
theorem existsState (t : Nat) : ∃ s, good (layout t) s ∧ painted t s := by
  let s : State := ⟨basePaint,fun i => pick (layout t) basePaint i 0⟩
  have h : good (layout t) s := ⟨baseProper _,fun i _ => (pickSpec _ _ _).1 _⟩
  exact ⟨_,h,genuine h⟩
def position (w : List Nat) :=
  let ds := (Wide.around w).map fun (i,j) => (j+3-i)%3
  (List.range 5).filter fun i => ds.count ds[i]! == 1
def readMark (t : Nat) (p : Pentagon (layout t)) (s : State) :=
  position ((trace (layout t) p).map (color s))
def agreesOn (t : Nat) (pins : List (Pentagon (layout t))) (s u : State) :=
  ∀ p ∈ pins, readMark t p s=readMark t p u
def narrow (t : Nat) (pins : List (Pentagon (layout t))) (s : State) :=
  ∀ q : Pentagon (layout t), (∀ v ∈ trace (layout t) q, liveN t v) → ∀ l : List Nat, l.Nodup →
   (∀ k ∈ l, ∃ u, painted t u ∧ (∀ i, i<bc t → (u.blocks i).size=24) ∧ agreesOn t pins s u ∧ readMark t q u=[k]) → l.length≤2
def firstRing (t i : Nat) (hi : i<bc t) : Pentagon (layout t) :=
  ⟨box i 0,box i 1,box i 11,box i 18,box i 10,by
     simp [loop5,wire,Wide.edges],by
     intro j k h
     simp at h
     rcases h with h|h|h|h|h <;> exact h.1.symm ▸ hi⟩
theorem pinBound {t : Nat} (pins : List (Pentagon (layout t))) (s : State)
    (hs : good (layout t) s) (h : narrow t pins s) :
    bc t ≤ pins.length ∧ count t < 33*pins.length := by
  apply lower t pins s hs
  intro i hi w
  obtain ⟨P,r,_⟩ := w
  obtain ⟨n,m,k⟩ := r [0,1,11,18,10] (by decide)
  have j := h (firstRing t i hi) (by simp [trace,firstRing,liveN,hi]) _ n (by
    intro z hz
    obtain ⟨_,u,gu,p,eq⟩ := k _ hz
    refine ⟨u,genuine gu,?_,fun q hq => congrArg position (p q hq).symm,eq⟩
    intro i hi
    have w := gu.2 i hi
    simp only [Wide.ok,Bool.and_eq_true,beq_iff_eq] at w
    exact w.1.1.1)
  omega
#print axioms pinBound
end Grid
