import FullMarks
namespace Grid
set_option maxHeartbeats 3000000
def rot5 {α : Type} : List α → List α
| [a,b,c,d,e] => [b,c,d,e,a]
| l => l
def rev5 {α : Type} : List α → List α
| [a,b,c,d,e] => [e,d,c,b,a]
| l => l
def step5 (k : Bool) {α : Type} (l : List α) := if k then rot5 l else rev5 l
def move5 (k : Bool) (i : Nat) := if k then (i+4)%5 else (8-i)%5
theorem allMoves :
    ∀ k : Bool, ∀ a b c d e : Fin 3, a≠b → b≠c → c≠d → d≠e → e≠a →
    let w := [a.val,b.val,c.val,d.val,e.val]
    position (step5 k w) = (position w).map (move5 k) ∧
    position w=[(mark [a,b,c,d,e]+2)%5] := by native_decide
variable {t : Nat}
def nodes (p : LiveRing t) := trace (layout t) p.val
inductive SameRing : LiveRing t → LiveRing t → Prop
| basic (k : Bool) (p q : LiveRing t) (eq : nodes q = step5 k (nodes p)) : SameRing p q
| refl (p : LiveRing t) : SameRing p p
| sym {p q : LiveRing t} : SameRing p q → SameRing q p
| trans {p q r : LiveRing t} : SameRing p q → SameRing q r → SameRing p r
theorem moveMarks (k : Bool) (p q : LiveRing t) (eq : nodes q = step5 k (nodes p))
    {s : State} (hs : painted t s) :
    fullMarks t s q=(fullMarks t s p).map (move5 k) := by
  obtain ⟨⟨a,b,c,d,e,f,_⟩,lv⟩ := p
  simp only [trace] at lv
  obtain ⟨u,v,w,x,y,_⟩ := f
  let val := fun z (h : liveN t z) => (⟨color s z,hs.1 z h⟩ : Fin 3)
  have A := lv a (by simp)
  have B := lv b (by simp)
  have C := lv c (by simp)
  have D := lv d (by simp)
  have E := lv e (by simp)
  have z := (allMoves k (val a A) (val b B) (val c C) (val d D) (val e E)
    (fun h => hs.2 a b A B u (congrArg Fin.val h)) (fun h => hs.2 b c B C v (congrArg Fin.val h))
    (fun h => hs.2 c d C D w (congrArg Fin.val h)) (fun h => hs.2 d e D E x (congrArg Fin.val h))
    (fun h => hs.2 e a E A y (congrArg Fin.val h))).1
  change position ((nodes q).map (color s))=_
  rw [eq]
  cases k <;> exact z
theorem unmove : ∀ k : Bool, ∀ i : Fin 5,
    (if k then (move5 k i.val+1)%5 else move5 k (move5 k i.val))=i.val := by native_decide
def undo (k : Bool) (i : Nat) := if k then (i+1)%5 else move5 k i
theorem invert (k : Bool) (s : State) (p : LiveRing t) :
    ((fullMarks t s p).map (move5 k)).map (undo k) = fullMarks t s p := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (fullMarks t s p)]
  apply List.map_congr_left
  intro i h
  have hi : i<5 := List.mem_range.mp (List.mem_filter.mp h).1
  cases k
  · exact unmove false ⟨i,hi⟩
  · exact unmove true ⟨i,hi⟩
theorem equivalent (p q : LiveRing t) (h : SameRing p q) {s u : State}
    (hs : painted t s) (hu : painted t u) :
    fullMarks t s p=fullMarks t u p ↔ fullMarks t s q=fullMarks t u q := by
  induction h with
  | refl => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | basic k p q eq =>
    rw [moveMarks k p q eq hs,moveMarks k p q eq hu]
    constructor
    · intro a; rw [a]
    intro a
    have z := congrArg (List.map (undo k)) a
    rwa [invert,invert] at z
def CompleteList (l : List (LiveRing t)) := ∀ p : LiveRing t, ∃ q ∈ l, SameRing p q
def signatureOn (l : List (LiveRing t)) (s : State) := l.map (fullMarks t s)
theorem onList (l : List (LiveRing t)) (s u : State)
    (h : signatureOn l s=signatureOn l u) : ∀ p ∈ l, fullMarks t s p=fullMarks t u p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [signatureOn,List.map_cons,List.cons.injEq] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl|z
    · exact h.1
    exact ih h.2 p z
theorem inventoryMultiplicity (ht : 0<t) (pins : List (Pentagon (layout t)))
    (s : State) (hs : good (layout t) s) (l : List (LiveRing t)) (complete : CompleteList l) :
    ∃ us : List State, (∀ u ∈ us, painted t u ∧ fixedSize t u ∧ agreesOn t pins s u) ∧
      (us.map (signatureOn l)).Nodup ∧ 5^(t*t-pins.length+(bc t-pins.length)) ≤ us.length := by
  obtain ⟨us,h,d,k⟩ := fullMultiplicity ht pins s hs
  refine ⟨us,h,transferND us _ _ d ?_,k⟩
  intro a ha b hb e
  funext p
  obtain ⟨q,m,r⟩ := complete p
  exact (equivalent p q r (h a ha).1 (h b hb).1).mpr (onList l a b e q m)
#print axioms inventoryMultiplicity
end Grid
