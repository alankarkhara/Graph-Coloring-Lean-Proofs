import WalkCount
namespace Grid
set_option maxHeartbeats 2500000
def Enough {α β : Type} (valid : α → Prop) (read : α → β → List Nat) (n : Nat) :=
  ∃ (pins : List β) (s : α), pins.length=n ∧ valid s ∧
    ∀ q : β, ∀ l : List Nat, l.Nodup →
    (∀ k ∈ l, ∃ u, valid u ∧ (∀ p ∈ pins, read s p=read u p) ∧ read u q=[k]) → l.length≤2
def Minimum (P : Nat → Prop) (n : Nat) := P n ∧ ∀ k, P k → n≤k
theorem minimumExists (P : Nat → Prop) (n : Nat) (h : P n) : ∃ m, Minimum P m := by
  induction n using Nat.strongRecOn
  case ind n ih =>
    by_cases z : ∃ k, k<n ∧ P k
    · obtain ⟨k,a,b⟩ := z
      exact ih k a b
    exact ⟨n,h,fun k e => Nat.le_of_not_gt (fun u => z ⟨k,u,e⟩)⟩
theorem pinAll {α β : Type} (valid : α → Prop) (read : α → β → List Nat)
    (s : α) (hs : valid s) (ps : List β) (h : ∀ p, p ∈ ps) : Enough valid read ps.length := by
  refine ⟨ps,s,rfl,hs,?_⟩
  intro q l nd m
  have eq (k : Nat) (hk : k ∈ l) : read s q=[k] := by
    obtain ⟨u,_,a,d⟩ := m k hk
    exact (a q (h q)).trans d
  match l with
  | [] => decide
  | [_] => simp
  | a::b::xs =>
    have e := (eq a (by simp)).symm.trans (eq b (by simp))
    simp at e; subst b; simp at nd
variable {t : Nat}
def linkedEnough (t : Nat) := Enough (good (layout t)) (fullMarks t)
def coreRead (f : Paint) (p : CoreRing t) := position (p.val.seq.map (fun x => (paint f x).val))
def coreEnough (t : Nat) := Enough (Proper t) (coreRead (t:=t))
def coreTarget (t i r : Nat) (hi : i<3*t+2) (hr : r<6*t) : CoreRing t :=
  ⟨⟨.e i r,.o i r,.s i r,.o i (r+1),.e i (r+1),
    by simp [edge],by simp [edge],by simp [edge],by simp [edge],by simp [edge],by simp⟩,by
    intro x hx
    simp [Ring.seq] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp [live] <;> omega⟩
theorem coreLower (ht : 0<t) {n : Nat} (e : coreEnough t n) : t*t≤n := by
  obtain ⟨pins,f,rfl,hf,h⟩ := e
  obtain ⟨l,_,k,m,ob⟩ := arbitraryPins ht (pins.map Subtype.val) f hf
  rw [List.length_map] at k
  cases l with
  | nil => simpa using k
  | cons z l =>
    obtain ⟨hi,hr⟩ := m z (by simp)
    let i := (target t z).col
    let r := (target t z).row
    have b := h (coreTarget t i r hi hr) (List.range 5) (List.nodup_range 5) (by
      intro j hj
      have u := List.mem_range.mp hj
      obtain ⟨g,v,w,c⟩ := ob (fun _ => (j+3)%5) (by intro _ _; exact Nat.mod_lt _ (by decide))
      refine ⟨g,v,?_,?_⟩
      · intro p hp
        have same := w p.val (List.mem_map.mpr ⟨_,hp,rfl⟩)
        have eq := congrArg (List.map Fin.val) same
        simp only [List.map_map] at eq
        exact congrArg position eq.symm
      have q := (allMoves true (g.even i r) (g.odd i r) (g.sub i r)
        (g.odd i (r+1)) (g.even i (r+1))
        (Ne.symm (v.horiz i r hi (by omega)).1) (Ne.symm (v.split i r hi hr).1)
        (v.split i r hi hr).2 (v.horiz i (r+1) hi hr).1 (Ne.symm (v.vert i r (by omega) hr))).2
      change coreRead g (coreTarget t i r hi hr)=[(mark (view g (target t z))+2)%5] at q
      rw [q,c z (by simp),show ((j+3)%5+2)%5=j by omega])
    simp at b
theorem linkedLower {n : Nat} (e : linkedEnough t n) : bc t≤n ∧ (vertices t).length<33*n := by
  obtain ⟨ps,s,rfl,hs,h⟩ := e
  have a : narrow t (ps.map Subtype.val) s := by
    intro p hp l d k
    apply h ⟨p,hp⟩ l d
    intro j hj
    obtain ⟨u,g,z,q,r⟩ := k j hj
    exact ⟨u,iffColor.mpr ⟨g,z⟩,fun x hx => q x.val (List.mem_map.mpr ⟨_,hx,rfl⟩),r⟩
  have z := pinBound _ s hs a
  rw [List.length_map] at z
  rw [order]
  exact z
theorem bothMinima (ht : 0<t) :
    ∃ m k, Minimum (linkedEnough t) m ∧ Minimum (coreEnough t) k ∧
      bc t≤m ∧ (vertices t).length<33*m ∧ t*t≤k ∧
      m≤(vertices t).length*256 ∧ k≤(vertices t).length*256 := by
  have g := geometry t ht
  obtain ⟨l,u,d⟩ := finiteLive g
  obtain ⟨r,v,f⟩ := finiteCore g
  obtain ⟨s,h,_⟩ := existsState t
  have a : linkedEnough t l.length := pinAll _ _ s h l d
  have b : coreEnough t r.length := pinAll _ _ basePaint (baseProper t) r f
  obtain ⟨m,A⟩ := minimumExists _ _ a
  obtain ⟨k,B⟩ := minimumExists _ _ b
  exact ⟨m,k,A,B,(linkedLower A.1).1,(linkedLower A.1).2,coreLower ht B.1,
    Nat.le_trans (A.2 _ a) u,Nat.le_trans (B.2 _ b) v⟩
#print axioms bothMinima
end Grid
