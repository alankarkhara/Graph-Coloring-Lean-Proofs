import Coloring
namespace Layout
open Chain Cut Rank
def tagged (a d : Bool) (j : Nat) : List Vertex :=
  ((List.range (size (a && d))).filter (fun k => decide (Internal (a && d) j k))).map (fun k => (1,k)) ++
  (if a then ((List.range 6).filter (fun k => perm k == j)).map (fun k => (0,k)) else []) ++
  (if d then ((List.range 6).filter (fun k => (if a then 6 else 0)+k == j)).map
    (fun k => (2,perm k)) else [])
theorem finite : ∀ a d : Bool, ∀ j : Fin 30, (a || d)=true → j.val<size (a && d) →
    (tagged a d j.val).Nodup ∧ (tagged a d j.val).length=4 := by native_decide
def decode (i : Nat) (u : Vertex) : Vertex :=
  if u.1=0 then (i-1,start (i-1)+u.2) else (i+u.1-1,u.2)
def tags (b i j : Nat) := tagged (decide (i≠0)) (decide (i+1<b)) j
theorem memTags (b i j : Nat) (x : Vertex) :
    x ∈ tags b i j ↔
    (∃ k, k<size (mid b i) ∧ Internal (mid b i) j k ∧ (1,k)=x) ∨
    (i≠0 ∧ ∃ k, k<6 ∧ perm k=j ∧ (0,k)=x) ∨
    (i+1<b ∧ ∃ k, k<6 ∧ start i+k=j ∧ (2,perm k)=x) := by
  by_cases hi : i=0
  · subst i; by_cases hd : 1<b <;> simp [tags,tagged,mid,start,hd,List.mem_map,and_assoc,or_assoc]
  · by_cases hd : i+1<b <;> simp [tags,tagged,mid,start,hd,hi,List.mem_map,and_assoc,or_assoc]
theorem inject (b i j : Nat) {x y : Vertex} (hx : x ∈ tags b i j) (hy : y ∈ tags b i j)
    (he : decode i x=decode i y) : x=y := by
  have p (z : Vertex) (hz : z ∈ tags b i j) : z.1=0 → i≠0 := by
    rcases (memTags _ _ _ _).mp hz with ⟨_,_,_,rfl⟩|⟨h,_⟩|⟨_,_,_,_,rfl⟩ <;> simp_all
  have := p x hx
  have := p y hy
  unfold decode at he
  split at he <;> split at he <;> simp only [Prod.mk.injEq] at he <;>
    exact Prod.ext (by omega) (by omega)
theorem neighbors (b : Nat) (hb : 2≤b) (x : Vertex) (hx : valid b x) :
    ∃ ns : List Vertex, ns.Nodup ∧ ns.length=4 ∧ ∀ y, y ∈ ns ↔ adj b x y := by
  obtain ⟨i,j⟩ := x
  obtain ⟨hi,hj⟩ := hx
  change i<b at hi
  change j<size (mid b i) at hj
  have hm : (decide (i≠0) && decide (i+1<b)) = mid b i := by simp [mid]
  have ht : (tags b i j).Nodup ∧ (tags b i j).length=4 :=
    finite _ _ (label (b:=b) (x:=(i,j)) ⟨hi,hj⟩) (by simp; omega) (by rw [hm]; exact hj)
  refine ⟨(tags b i j).map (decode i),?_,by simpa using ht.2,?_⟩
  · have help (l : List Vertex) (hd : l.Nodup) (sub : ∀ u ∈ l, u ∈ tags b i j) :
        (l.map (decode i)).Nodup := by
      induction l with
      | nil => simp
      | cons u l ih =>
        rw [List.nodup_cons] at hd
        rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,ih hd.2 (fun v hv => sub v (by simp [hv]))⟩
        intro h
        obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
        exact hd.1 (inject _ _ _ (sub v (by simp [hv])) (sub u (by simp)) eq ▸ hv)
    exact help _ ht.1 (fun _ h => h)
  · intro y
    rw [List.mem_map]
    constructor
    · rintro ⟨z,hz,rfl⟩
      rcases (memTags _ _ _ _).mp hz with ⟨k,hk,he,rfl⟩|⟨hn,k,hk,he,rfl⟩|⟨hn,k,hk,he,rfl⟩
      · have : decode i (1,k)=(i,k) := by simp [decode]
        rw [this]
        exact ⟨⟨hi,hj⟩,⟨hi,hk⟩,Or.inl ⟨rfl,he⟩⟩
      · change adj b (i,j) (i-1,start (i-1)+k)
        refine ⟨⟨hi,hj⟩,⟨by change i-1<b; omega,?_⟩,Or.inr (Or.inr
          ⟨k,hk,rfl,show i=i-1+1 by omega,he.symm⟩)⟩
        change start (i-1)+k<size (mid b (i-1))
        unfold start size; split <;> split <;> omega
      · have : decode i (2,perm k)=(i+1,perm k) := by simp [decode]
        rw [this]
        refine ⟨⟨hi,hj⟩,⟨hn,?_⟩,Or.inr (Or.inl ⟨k,hk,he.symm,rfl,rfl⟩)⟩
        change perm k<size (mid b (i+1))
        have := permRange hk; unfold size; split <;> omega
    · obtain ⟨r,t⟩ := y
      rintro ⟨_,⟨hr,ht⟩,h⟩
      change r<b at hr
      change t<size (mid b r) at ht
      simp only [cross] at h
      rcases h with ⟨e,h⟩|⟨k,hk,u,v,w⟩|⟨k,hk,u,v,w⟩
      · change i=r at e; subst r
        exact ⟨(1,t),(memTags _ _ _ _).mpr (Or.inl ⟨t,ht,h,rfl⟩),by simp [decode]⟩
      · change r=i+1 at v
        change t=perm k at w
        exact ⟨(2,perm k),(memTags _ _ _ _).mpr (Or.inr (Or.inr ⟨by omega,k,hk,u.symm,rfl⟩)),
          by simp [decode,v,w]⟩
      · change i=r+1 at v
        change t=start r+k at u
        exact ⟨(0,k),(memTags _ _ _ _).mpr (Or.inr (Or.inl ⟨by omega,k,hk,w.symm,rfl⟩)),
          by simp [decode,v,u]⟩
#print axioms neighbors
end Layout
