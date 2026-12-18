import Undirected
namespace Grid
variable {t : Nat}
theorem singleMark {s : State} (hs : painted t s) (p : LiveRing t) :
    ∃ k : Nat, k<5 ∧ fullMarks t s p=[k] := by
  obtain ⟨⟨a,b,c,d,e,f,_⟩,lv⟩ := p
  simp only [trace] at lv
  obtain ⟨u,v,w,x,y,_⟩ := f
  let val := fun z (h : liveN t z) => (⟨color s z,hs.1 z h⟩ : Fin 3)
  have A := lv a (by simp)
  have B := lv b (by simp)
  have C := lv c (by simp)
  have D := lv d (by simp)
  have E := lv e (by simp)
  have z := (allMoves true (val a A) (val b B) (val c C) (val d D) (val e E)
    (fun h => hs.2 a b A B u (congrArg Fin.val h)) (fun h => hs.2 b c B C v (congrArg Fin.val h))
    (fun h => hs.2 c d C D w (congrArg Fin.val h)) (fun h => hs.2 d e D E x (congrArg Fin.val h))
    (fun h => hs.2 e a E A y (congrArg Fin.val h))).2
  exact ⟨_,Nat.mod_lt _ (by decide : 0<5),z⟩
theorem supportMem (ps : Pins t) (s : State) (p : LiveRing t) (k : Nat) :
    k ∈ support ps s p ↔ possible ps s p k := by
  letI : Decidable (possible ps s p k) := Classical.propDecidable _
  rw [support,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨u,hu,_,_,e⟩ := h
  obtain ⟨j,m,q⟩ := singleMark hu p
  rw [e] at q
  simp at q
  exact List.mem_range.mpr (q.symm ▸ m)
theorem capLe (ps : Pins t) (s : State) {p q : LiveRing t} (r : SameRing p q) :
    cap ps s p≤cap ps s q := by
  let L := support ps s p
  have pick (k : Nat) : ∃ j : Nat, k ∈ L → j ∈ support ps s q ∧
      ∃ u, painted t u ∧ fullMarks t u p=[k] ∧ fullMarks t u q=[j] := by
    by_cases h : k ∈ L
    · obtain ⟨u,a,b,c,d⟩ := (supportMem _ _ _ _).mp h
      obtain ⟨j,_,f⟩ := singleMark a q
      exact ⟨j,fun _ => ⟨(supportMem _ _ _ _).mpr ⟨u,a,b,c,f⟩,u,a,d,f⟩⟩
    exact ⟨0,fun z => (h z).elim⟩
  let F := fun k => Classical.choose (pick k)
  have n : L.Nodup := (List.nodup_range _).sublist (List.filter_sublist _)
  have nd := ndImage L F n (by
    intro i hi j hj eq
    obtain ⟨x,a,b,c⟩ := (Classical.choose_spec (pick i) hi).2
    obtain ⟨y,d,e,f⟩ := (Classical.choose_spec (pick j) hj).2
    have z := (equivalent p q r a d).mpr (c.trans ((congrArg (fun k => [k]) eq).trans f.symm))
    rw [b,e] at z; simpa using z)
  have h := Cut.subsetSize (m:=support ps s q) nd (by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact (Classical.choose_spec (pick i) hi).1)
  rw [List.length_map] at h
  exact h
theorem zeroDelta (f : LiveRing t → Nat) (l : List (LiveRing t)) :
    delta f l=0 ↔ ∀ p ∈ l, f p≤2 := by
  induction l with
  | nil => simp [delta,totalBy]
  | cons a l ih =>
    change f a-2+delta f l=0 ↔ _
    rw [show f a-2+delta f l=0 ↔ f a≤2 ∧ delta f l=0 by omega,ih]
    simp
def zeroPins (l : List (LiveRing t)) (k : Nat) :=
  ∃ (ps : List (LiveRing t)) (s : State), ps.length=k ∧ DistinctList ps ∧
    (∀ p ∈ ps, p ∈ l) ∧ good (layout t) s ∧ delta (cap (ps.map Subtype.val) s) l=0
theorem minDelta (l : List (LiveRing t)) (d : DistinctList l) (h : CompleteList l) :
    ∃ k, Minimum (zeroPins l) k ∧ bc t≤k ∧ k≤l.length := by
  obtain ⟨s,a,b⟩ := existsState t
  have seed : zeroPins l l.length := by
    refine ⟨l,s,rfl,d,fun _ m => m,a,(zeroDelta _ _).mpr ?_⟩
    intro p hp
    obtain ⟨j,_,q⟩ := singleMark b p
    have nd : (support (l.map Subtype.val) s p).Nodup :=
      (List.nodup_range _).sublist (List.filter_sublist _)
    have u := Cut.subsetSize (m:=[j]) nd (by
      intro i hi
      obtain ⟨v,_,_,e,f⟩ := (supportMem _ _ _ _).mp hi
      have eq : fullMarks t s p=fullMarks t v p := e p.val (List.mem_map.mpr ⟨_,hp,rfl⟩)
      rw [q,f] at eq; simpa using (List.cons.inj eq).1.symm)
    exact Nat.le_trans u (by simp)
  obtain ⟨k,z⟩ := minimumExists _ _ seed
  refine ⟨k,z,?_,z.2 _ seed⟩
  obtain ⟨ps,u,sz,_,_,v,e⟩ := z.1
  have bound : linkedEnough t k := by
    refine ⟨ps,u,sz,v,?_⟩
    intro p L n m
    obtain ⟨q,hq,r⟩ := h p
    apply Nat.le_trans _ (Nat.le_trans (capLe _ _ r) ((zeroDelta _ _).mp e q hq))
    apply Cut.subsetSize n
    intro j hj
    obtain ⟨w,g,a1,b1⟩ := m j hj
    obtain ⟨g1,g2⟩ := iffColor.mp g
    apply (supportMem _ _ _ _).mpr
    refine ⟨w,g1,g2,?_,b1⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact a1 y hy
  exact (linkedLower bound).1
#print axioms minDelta
end Grid
