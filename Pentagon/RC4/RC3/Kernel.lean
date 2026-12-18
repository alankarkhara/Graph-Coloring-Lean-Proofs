import Assembly
namespace Basis
open Linear Chain Rank Layout Cut
set_option maxHeartbeats 4000000
theorem joinValid {b i : Nat} (hi : i+1<b) (q) (hq : q ∈ joins5 i) :
    valid5 (adj b) q := by
  let L := Basis.L i
  let R := Basis.R i
  have link (j : Nat) (hj : j<6) : adj b (L j) (R (perm j)) := by
    refine ⟨⟨by change i<b; omega,?_⟩,⟨hi,?_⟩,Or.inr (Or.inl ⟨j,hj,rfl,rfl,rfl⟩)⟩
    · change start i+j<size (mid b i)
      unfold start size
      split <;> split <;> omega
    · change perm j<size (mid b (i+1))
      have := permRange hj
      unfold size
      split <;> omega
  have path (m : Bool) (s j : Nat) (hs : s=0 ∨ s=6 ∧ m=true) (hj : j<5) :
      Internal m (s+j) (s+(j+1)) := by
    have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    cases m <;> rcases hs with rfl|⟨rfl,hx⟩ <;> try contradiction
    all_goals rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
  have left (j : Nat) (hj : j<5) : adj b (L j) (L (j+1)) := by
    apply internalAdj (by omega)
    apply path _ _ _ _ hj
    by_cases hz : i=0 <;> simp [mid,start,hz,hi]
  have right (j : Nat) (hj : j<5) : adj b (R j) (R (j+1)) := by
    apply internalAdj hi
    simpa using path (mid b (i+1)) 0 j (Or.inl rfl) hj

  simp [joins5] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact ⟨(flip (left 4 (by decide))),(link 4 (by decide)),(right 3 (by decide)),(right 4 (by decide)),(flip (link 5 (by decide))),by simp [Basis.L,Basis.R]⟩
  · exact ⟨(flip (left 3 (by decide))),(flip (left 2 (by decide))),(link 2 (by decide)),(flip (right 3 (by decide))),(flip (link 4 (by decide))),by simp [Basis.L,Basis.R]⟩
  · exact ⟨(flip (left 2 (by decide))),(flip (left 1 (by decide))),(link 1 (by decide)),(flip (right 1 (by decide))),(flip (link 3 (by decide))),by simp [Basis.L,Basis.R]⟩
  · exact ⟨(flip (left 1 (by decide))),(link 1 (by decide)),(right 2 (by decide)),(right 3 (by decide)),(flip (link 2 (by decide))),by simp [Basis.L,Basis.R]⟩
  · exact ⟨(flip (left 0 (by decide))),(link 0 (by decide)),(right 0 (by decide)),(right 1 (by decide)),(flip (link 1 (by decide))),by simp [Basis.L,Basis.R]⟩
theorem valid (b : Nat) (q) (h : q ∈ basis b) : valid5 (adj b) q := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨i,hi,hq⟩ := (inSeams _ _).mp h
    exact joinValid (by omega) _ hq
  · obtain ⟨i,hi,hq⟩ := (inBlocks _ _ _).mp h
    obtain ⟨⟨a,c,d,e,f⟩,ht,rfl⟩ := List.mem_map.mp hq
    obtain ⟨ac,cd,de,ef,fa,hn⟩ := localValid _ _ ht
    exact ⟨internalAdj hi ac,internalAdj hi cd,internalAdj hi de,internalAdj hi ef,
      internalAdj hi fa,by simpa [lift5,inside] using hn⟩
theorem joinZero {w : Form} {b i : Nat} (ha : anti w)
    (hc : zero (rows (basis b)) w) (hi : i+1<b) :
    Rank.seam (localW w i) (localW w (i+1)) (start i) (matchW w i) := by
  have hz (q : Q) (h : q ∈ joins5 i) : circ q w%3=0 :=
    hc _ (List.mem_map.mpr ⟨q,List.mem_append.mpr (Or.inl
      ((inSeams _ _).mpr ⟨i,by omega,h⟩)),rfl⟩)
  unfold Rank.seam localW matchW
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h := hz ((L i 1),(L i 0),(R i 0),(R i 1),(R i 2)) (by simp [joins5])
    simp only [circ] at h
    rw [ha (L i 1) (R i 2), ha (L i 0) (L i 1)] at h
    simp only [L,R,perm] at h ⊢
    omega
  · have h := hz ((L i 2),(L i 1),(R i 2),(R i 3),(R i 4)) (by simp [joins5])
    simp only [circ] at h
    rw [ha (L i 2) (R i 4), ha (L i 1) (L i 2)] at h
    simp only [L,R,perm] at h ⊢
    omega
  · have h := hz ((L i 3),(L i 2),(L i 1),(R i 2),(R i 1)) (by simp [joins5])
    simp only [circ] at h
    rw [ha (R i 1) (R i 2), ha (L i 3) (R i 1), ha (L i 2) (L i 3), ha (L i 1) (L i 2)] at h
    simp only [L,R,perm] at h ⊢
    omega
  · have h := hz ((L i 4),(L i 3),(L i 2),(R i 4),(R i 3)) (by simp [joins5])
    simp only [circ] at h
    rw [ha (R i 3) (R i 4), ha (L i 4) (R i 3), ha (L i 3) (L i 4), ha (L i 2) (L i 3)] at h
    simp only [L,R,perm] at h ⊢
    omega
  · have h := hz ((L i 5),(L i 4),(R i 3),(R i 4),(R i 5)) (by simp [joins5])
    simp only [circ] at h
    rw [ha (L i 5) (R i 5), ha (L i 4) (L i 5)] at h
    simp only [L,R,perm] at h ⊢
    omega
theorem kernel {b : Nat} {w : Form} (ha : anti w) (hc : zero (rows (basis b)) w) :
    ∃ p : Vertex → Int, ∀ x y, adj b x y → (w x y - (p y - p x))%3=0 := by
  have hw (i : Nat) (hi : i<b) : Anti (localW w i) ∧ selected (mid b i) (localW w i) := by
    refine ⟨fun a c => ha (i,a) (i,c),?_⟩
    rintro ⟨a,c,d,e,f⟩ h
    exact hc _ (List.mem_map.mpr ⟨lift5 (inside i) (a,c,d,e,f),List.mem_append.mpr
      (Or.inr ((inBlocks _ _ _).mpr ⟨i,hi,List.mem_map.mpr ⟨_,h,rfl⟩⟩)),rfl⟩)
  obtain ⟨f,hf,hg⟩ := align b (localW w) (matchW w) hw (fun _ hi => joinZero ha hc hi)
  have step (x y : Vertex) (hy : Layout.valid b y) (he : cross x y) :
      (w x y - (f y.1 y.2 - f x.1 x.2))%3=0 := by
    rcases x with ⟨i,u⟩
    rcases y with ⟨j,v⟩
    simp only [cross] at he
    obtain ⟨k,hk,hu,hj,hv⟩ := he
    change u=start i+k at hu
    change j=i+1 at hj
    change v=perm k at hv
    subst u j v
    exact hg _ hy.1 k hk
  refine ⟨fun x => f x.1 x.2,?_⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ ⟨hx,hy,he|he|he⟩
  · obtain ⟨h,hm⟩ := he
    change i=j at h
    subst j
    rcases hm with hm|hm
    · exact useEdges (hf i hx.1) _ _ hm
    · exact backward (hw i hx.1).1 (useEdges (hf i hx.1) _ _ hm)
  · exact step _ _ hy he
  · have hh := step _ _ hx he
    rw [ha] at hh
    dsimp only at hh ⊢
    omega

end Basis
