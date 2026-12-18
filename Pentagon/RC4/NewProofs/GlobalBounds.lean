import Supports
namespace Grid
open Node
variable {t : Nat}
def centerNode (t z : Nat) := base (.s (target t z).col (target t z).row)
def Focus (z : Nat) (p : LiveRing t) :=
  centerNode t z ∈ nodes p ∧ (∀ w, centerNode t w ∈ nodes p → w=z)
theorem coreWide (ht : 0<t) (pins : Pins t) (s : State) (hs : good (layout t) s) :
    ∃ l : List (LiveRing t), WideList (cap pins s) l ∧ t*t-pins.length≤l.length ∧
    3*(t*t-pins.length)≤delta (cap pins s) l ∧ ∀ p ∈ l, ∃ z, Focus z p := by
  have sh := short (layout t) (fun i _ => placed t i)
  obtain ⟨a,_,F,nd,_,n,_,bound,_,real,_⟩ := independent (layout t) ht (tags sh pins) s hs
  simp only [tags,List.length_map] at n
  have build (xs : List Nat) (d : xs.Nodup) (sub : ∀ z ∈ xs, z ∈ a) :
      ∃ l : List (LiveRing t), WideList (cap pins s) l ∧ xs.length=l.length ∧
      3*xs.length≤delta (cap pins s) l ∧ ∀ p ∈ l, ∃ z ∈ xs, Focus z p := by
    induction xs with
    | nil => exact ⟨[],by simp [WideList,DistinctList,delta,totalBy]⟩
    | cons z xs ih =>
      obtain ⟨ne,d1⟩ := List.nodup_cons.mp d
      obtain ⟨l,u,e,g,y⟩ := ih d1 (fun i m => sub i (by simp [m]))
      have hz := sub z (by simp)
      obtain ⟨hi,hr⟩ := valid t z ht (bound z hz)
      let p := faceRing t _ _ hi hr
      have f : Focus z p := by
        constructor
        · simp [p,nodes,faceRing,centerNode,trace]
        intro w hw
        simp [p,nodes,faceRing,centerNode,trace] at hw
        have eq : target t w=target t z := by
          simpa [target] using hw
        exact (own t w).symm.trans ((congrArg (owner t) eq).trans (own t z))
      have big : 5≤cap pins s p := by
        apply supports pins s p (List.range 5) (List.nodup_range 5)
        intro k hk
        have b := List.mem_range.mp hk
        let x : Nat → Five.Index := fun _ => ⟨(k+3)%5,by omega⟩
        let U := F x x
        obtain ⟨m,w,c⟩ := real x x
        refine ⟨b,U,m,transferPins sh w,?_⟩
        let i := (target t z).col
        let r := (target t z).row
        have q := (allMoves true (U.core.even i r) (U.core.odd i r) (U.core.sub i r)
          (U.core.odd i (r+1)) (U.core.even i (r+1))
          (Ne.symm (m.1.horiz i r hi (by omega)).1) (Ne.symm (m.1.split i r hi hr).1)
          (m.1.split i r hi hr).2 (m.1.horiz i (r+1) hi hr).1 (Ne.symm (m.1.vert i r (by omega) hr))).2
        change fullMarks t U p=[(code t U z+2)%5] at q
        have zz : code t U z=(k+3)%5 := c z hz
        rw [q,zz,show ((k+3)%5+2)%5=k by omega]
      refine ⟨p::l,⟨List.pairwise_cons.mpr ⟨?_,u.1⟩,?_⟩,by simp [e],?_,?_⟩
      · intro q m r
        obtain ⟨j,hj,jj⟩ := y q m
        exact ne ((f.2 j ((ringNodes r _).mpr jj.1)) ▸ hj)
      · intro q m
        rcases List.mem_cons.mp m with rfl|a1
        · omega
        exact u.2 _ a1
      · change 3*xs.length.succ ≤ cap pins s p-2 + delta (cap pins s) l
        omega
      · intro q m
        rcases List.mem_cons.mp m with rfl|a1
        · exact ⟨z,by simp,f⟩
        obtain ⟨j,hj,jj⟩ := y q a1
        exact ⟨j,by simp [hj],jj⟩
  obtain ⟨l,u,e,g,y⟩ := build a nd (fun _ m => m)
  refine ⟨l,u,by omega,by omega,?_⟩
  intro p hp
  obtain ⟨i,_,m⟩ := y p hp
  exact ⟨i,m⟩
theorem extendWide (f : LiveRing t → Nat) (l : List (LiveRing t)) (d : DistinctList l) :
    ∃ r : List (LiveRing t), DistinctList r ∧ CompleteList r ∧ wideCount f l≤wideCount f r ∧
      delta f l≤delta f r := by
  obtain ⟨all,_,h⟩ := hasInventory t
  have add (xs : List (LiveRing t)) :
      ∃ r : List (LiveRing t), DistinctList r ∧ (∀ p ∈ xs, ∃ q ∈ r, SameRing p q) ∧
        wideCount f l≤wideCount f r ∧ delta f l≤delta f r := by
    induction xs with
    | nil => exact ⟨l,d,by simp⟩
    | cons a xs ih =>
      obtain ⟨r,k,m,u,v⟩ := ih
      by_cases e : ∃ q ∈ r, SameRing a q
      · refine ⟨r,k,?_,u,v⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl|z
        · exact e
        exact m p z
      refine ⟨a::r,List.pairwise_cons.mpr ⟨fun q z g => e ⟨q,z,g⟩,k⟩,?_,?_,?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|z
        · exact ⟨_,by simp,SameRing.refl _⟩
        obtain ⟨q,z1,z2⟩ := m p z
        exact ⟨q,by simp [z1],z2⟩
      · exact Nat.le_trans u (Nat.le_add_left _ _)
      exact Nat.le_trans v (Nat.le_add_left _ _)
  obtain ⟨r,k,m,u,v⟩ := add all
  refine ⟨r,k,?_,u,v⟩
  intro p
  obtain ⟨q,z,e⟩ := h p
  obtain ⟨a,j,g⟩ := m q z
  exact ⟨a,j,e.trans g⟩
theorem globalBounds (ht : 0<t) (pins : Pins t) (s : State) (hs : good (layout t) s) :
    ∃ l : List (LiveRing t), DistinctList l ∧ CompleteList l ∧
      11*(bc t-pins.length)+(t*t-pins.length) ≤ wideCount (cap pins s) l ∧
      16*(bc t-pins.length)+3*(t*t-pins.length) ≤ delta (cap pins s) l ∧
      ∃ us : List State, (∀ u ∈ us, painted t u ∧ fixedSize t u ∧ agreesOn t pins s u) ∧
        (us.map (signatureOn l)).Nodup ∧ 5^(t*t-pins.length+(bc t-pins.length)) ≤ us.length := by
  obtain ⟨a,d,k,m,y⟩ := coreWide ht pins s hs
  obtain ⟨b,e,u,v,z⟩ := blocksWide pins s hs
  have w := combine d e (by
    intro p hp q hq same
    obtain ⟨j,f⟩ := y p hp
    obtain ⟨i,r,_,g⟩ := z q hq
    have ne := (ringNodes same _).mp f.1
    unfold boxTrace at g
    rw [g] at ne
    simp [centerNode] at ne)
  obtain ⟨r,nd,h,wide,defect⟩ := extendWide _ _ w.1
  rw [(onWide w).1,List.length_append] at wide
  unfold delta at m v defect
  rw [plusBy] at defect
  refine ⟨r,nd,h,by omega,?_,inventoryMultiplicity ht pins s hs r h⟩
  unfold delta
  omega
#print axioms globalBounds
end Grid
