import Deficit
namespace Layout
open Chain Cut
def sides (w : Walk5) : List (Vertex × Vertex) :=
  [(w.a,w.b),(w.b,w.c),(w.c,w.d),(w.d,w.e),(w.e,w.a)]
def uses (w : Walk5) (u v : Vertex) := (u,v) ∈ sides w ∨ (v,u) ∈ sides w
def same (w z : Walk5) := ∀ u v, uses w u v ↔ uses z u v
def complete (b : Nat) (xs : List Walk5) :=
  (∀ w ∈ xs, cycle b w) ∧ xs.Pairwise (fun x y => ¬same x y) ∧
  ∀ w, cycle b w → ∃ y ∈ xs, same w y
def vertices (b : Nat) : List Vertex :=
  (List.range b).bind fun i => (List.range (size (mid b i))).map fun j => (i,j)
theorem enumerated {b x} (h : valid b x) : x ∈ vertices b :=
  List.mem_bind.mpr ⟨x.1,List.mem_range.mpr h.1,List.mem_map.mpr ⟨x.2,List.mem_range.mpr h.2,rfl⟩⟩
def tuples (b : Nat) :=
  let vs := vertices b
  vs.bind fun a => vs.bind fun c => vs.bind fun d => vs.bind fun e =>
  vs.map fun f => (⟨a,c,d,e,f,fun _ _ _ _ _ => True⟩ : Walk5)
theorem exhaustive {b w} (h : cycle b w) : ∃ t ∈ tuples b, cycle b t ∧ same w t := by
  obtain ⟨a,c,d,e,f,p⟩ := w
  obtain ⟨x,y,z,u,v,n⟩ := h
  refine ⟨⟨a,c,d,e,f,fun _ _ _ _ _ => True⟩,?_,⟨x,y,z,u,v,n⟩,fun _ _ => Iff.rfl⟩
  exact List.mem_bind.mpr ⟨a,enumerated x.1,List.mem_bind.mpr
    ⟨c,enumerated y.1,List.mem_bind.mpr ⟨d,enumerated z.1,List.mem_bind.mpr
      ⟨e,enumerated u.1,List.mem_map.mpr ⟨f,enumerated v.1,rfl⟩⟩⟩⟩⟩
theorem supplement (b : Nat) (ys : List Walk5)
    (base : ∀ w ∈ ys, cycle b w) (nd : ys.Pairwise (fun x y => ¬same x y)) (xs : List Walk5) :
    ∃ zs, (∀ w ∈ ys++zs, cycle b w) ∧ (ys++zs).Pairwise (fun x y => ¬same x y) ∧
      ∀ w ∈ xs, cycle b w → ∃ y ∈ ys++zs, same w y := by
  induction xs with
  | nil => exact ⟨[],by simpa,by simpa,by simp⟩
  | cons t xs ih =>
    obtain ⟨zs,hv,hn,hc⟩ := ih
    by_cases h : cycle b t ∧ ¬∃ y ∈ ys++zs, same t y
    · refine ⟨zs++[t],?_⟩
      rw [← List.append_assoc]
      refine ⟨?_,?_,?_⟩
      · intro w hw
        rcases List.mem_append.mp hw with hw|hw
        · exact hv _ hw
        · simp at hw; exact hw.symm ▸ h.1
      · refine List.pairwise_append.mpr ⟨hn,by simp,?_⟩
        intro w hw z hz he
        simp at hz; subst z
        exact h.2 ⟨w,hw,fun a c => (he a c).symm⟩
      · intro w hw ht
        rcases List.mem_cons.mp hw with rfl|hw
        · exact ⟨_,by simp,fun _ _ => Iff.rfl⟩
        · obtain ⟨z,hz,eq⟩ := hc _ hw ht
          exact ⟨z,List.mem_append.mpr (Or.inl hz),eq⟩
    · refine ⟨zs,hv,hn,?_⟩
      intro w hw ht
      rcases List.mem_cons.mp hw with rfl|hw
      · exact Classical.byContradiction fun h' => h ⟨ht,h'⟩
      · exact hc _ hw ht
theorem inventory (b : Nat) : ∃ rest, complete b (reps b ++ rest) := by
  have base (w) (hw : w ∈ reps b) : cycle b w := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact real b i (List.mem_range.mp hi)
  have nd : (reps b).Pairwise (fun x y => ¬same x y) := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_range b)
    intro i j hn h
    have ht : uses (witness b j) (witness b i).a (witness b i).b :=
      (h _ _).mp (Or.inl (by simp [sides]))
    have first : (witness b i).a.1=i := by
      unfold witness; split <;> first | rfl | split <;> rfl
    apply hn
    rw [← first]
    generalize (witness b i).a=u at *
    generalize (witness b i).b=v at *
    unfold witness at ht
    split at ht <;> try split at ht
    all_goals simp [uses,sides,indicator] at ht
    all_goals rcases ht with (⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩)|
      (⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩) <;> rfl
  obtain ⟨zs,hv,hn,hc⟩ := supplement b _ base nd (tuples b)
  refine ⟨zs,hv,hn,?_⟩
  intro w hw
  obtain ⟨t,ht,cy,eq⟩ := exhaustive hw
  obtain ⟨y,hy,eq'⟩ := hc _ ht cy
  exact ⟨y,hy,fun u v => (eq u v).trans (eq' u v)⟩
theorem deficit (b : Nat) (hb : 2≤b) :
    ∃ qs, complete b qs ∧ ∀ ws, (∀ w ∈ ws, cycle b w) → (∃ s, solution b ws s) →
      b-2*ws.length ≤ delta b ws qs ∧
      (delta b ws qs=0 → (30*b-12+71)/60 ≤ ws.length) := by
  obtain ⟨rest,h⟩ := inventory b
  refine ⟨_,h,?_⟩
  intro ws hc hv
  have := sumBound b hb ws hc hv rest
  exact ⟨this,by omega⟩
#print axioms deficit
end Layout
