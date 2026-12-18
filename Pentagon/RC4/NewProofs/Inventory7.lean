import Orientation
namespace Grid
variable {t : Nat}
def wordsOf {α : Type} (l : List α) : Nat → List (List α)
| 0 => [[]]
| n+1 => l.bind (fun x => (wordsOf l n).map (List.cons x))
theorem coveredWords {α : Type} (l w : List α) (h : ∀ x ∈ w, x ∈ l) :
    w ∈ wordsOf l w.length := by
  induction w with
  | nil => simp [wordsOf]
  | cons x w ih =>
    rw [List.length_cons,wordsOf]
    exact List.mem_bind.mpr ⟨x,h x (by simp),List.mem_map.mpr ⟨w,ih (fun y hy => h y (by simp [hy])),rfl⟩⟩
theorem nodesInj {p q : LiveRing t} (h : nodes p=nodes q) : p=q := by
  obtain ⟨⟨a,b,c,d,e,_,_⟩,_⟩ := p
  obtain ⟨⟨f,g,i,j,k,_,_⟩,_⟩ := q
  simp [nodes,trace] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl
def DistinctList (l : List (LiveRing t)) := l.Pairwise (fun p q => ¬SameRing p q)
theorem selectList (w : List (List Node)) :
    ∃ l : List (LiveRing t), DistinctList l ∧
      ∀ p : LiveRing t, nodes p ∈ w → ∃ q ∈ l, SameRing p q := by
  induction w with
  | nil => exact ⟨[],by simp [DistinctList]⟩
  | cons x w ih =>
    obtain ⟨l,d,h⟩ := ih
    by_cases k : ∃ p : LiveRing t, nodes p=x ∧ ¬∃ q ∈ l, SameRing p q
    · obtain ⟨p,rfl,u⟩ := k
      refine ⟨p::l,List.pairwise_cons.mpr ⟨fun q m e => u ⟨q,m,e⟩,d⟩,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with z|z
      · rw [nodesInj z]; exact ⟨p,by simp,.refl p⟩
      obtain ⟨q,m,r⟩ := h a z
      exact ⟨q,by simp [m],r⟩
    refine ⟨l,d,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with z|z
    · exact Classical.byContradiction (fun u => k ⟨a,z,u⟩)
    exact h a z
theorem hasInventory (t : Nat) :
    ∃ l : List (LiveRing t), DistinctList l ∧ CompleteList l := by
  obtain ⟨l,d,h⟩ := selectList (t:=t) (wordsOf (vertices t) 5)
  refine ⟨l,d,fun p => h p ?_⟩
  exact coveredWords (vertices t) (nodes p) (fun x m => (enumerates t x).mpr (p.property x m))
theorem signatureCount (ht : 0<t) (pins : List (Pentagon (layout t)))
    (s : State) (hs : good (layout t) s) :
    ∃ l : List (LiveRing t), DistinctList l ∧ CompleteList l ∧
    ∃ us : List State, (∀ u ∈ us, painted t u ∧ fixedSize t u ∧ agreesOn t pins s u) ∧
      (us.map (signatureOn l)).Nodup ∧ 5^(t*t-pins.length+(bc t-pins.length)) ≤ us.length := by
  obtain ⟨l,d,h⟩ := hasInventory t
  exact ⟨l,d,h,inventoryMultiplicity ht pins s hs l h⟩
#print axioms signatureCount
end Grid
