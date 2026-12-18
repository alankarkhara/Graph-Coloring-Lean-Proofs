import Recognition
namespace Recognition
open Layout Chain Cut
theorem small {α : Type} [DecidableEq α] (xs ys : List α) (hd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hd
    have hx := sub x (by simp)
    have hz := ih (ys.erase x) hd.2 (by
      intro z hz
      have hn : z≠x := fun h => hd.1 (h ▸ hz)
      exact (List.mem_erase_of_ne hn).mpr (sub z (by simp [hz])))
    rw [List.length_erase_of_mem hx] at hz
    have : ys≠[] := by intro e; subst ys; contradiction
    have : 0<ys.length := by cases ys <;> simp_all
    simp; omega
theorem tight {α : Type} [DecidableEq α] (xs ys : List α) (hd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) (hl : xs.length=ys.length) : ys.Nodup := by
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    have h : y ∉ ys := by
      intro h
      have := small xs ys hd (by
        intro z hz
        rcases List.mem_cons.mp (sub z hz) with rfl|t <;> assumption)
      rw [List.length_cons] at hl; omega
    have hy : y ∈ xs := by
      apply Classical.byContradiction; intro hm
      have := small xs ys hd (by
        intro z hz
        rcases List.mem_cons.mp (sub z hz) with rfl|t
        · contradiction
        · exact t)
      rw [List.length_cons] at hl; omega
    apply List.nodup_cons.mpr
    refine ⟨h,ih (xs.erase y) (List.Nodup.erase _ hd) ?_ ?_⟩
    · intro z hz
      rcases List.mem_cons.mp (sub z (List.mem_of_mem_erase hz)) with rfl|t
      · exact False.elim (hd.not_mem_erase hz)
      · exact t
    · rw [List.length_erase_of_mem hy,hl,List.length_cons]; omega
theorem injMap {α β : Type} (xs : List α) (f : α → β) (hd : (xs.map f).Nodup)
    (x y : α) (hx : x ∈ xs) (hy : y ∈ xs) (he : f x=f y) : x=y := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    rw [List.map_cons,List.nodup_cons] at hd
    rcases List.mem_cons.mp hx with rfl|hxx <;> rcases List.mem_cons.mp hy with rfl|hyy
    · rfl
    · exact False.elim (hd.1 (List.mem_map.mpr ⟨_,hyy,he.symm⟩))
    · exact False.elim (hd.1 (List.mem_map.mpr ⟨_,hxx,he⟩))
    · exact ih hd.2 hxx hyy
def targetConnected (vs : List Nat) (r : Nat → Nat → Bool) :=
  ∀ P : Nat → Prop, (∃ x ∈ vs, P x) →
    (∀ x ∈ vs, P x → ∀ y ∈ vs, r x y=true → P y) → ∀ x ∈ vs, P x
def cover (b : Nat) (vs : List Nat) (r : Nat → Nat → Bool) (f : Vertex → Nat) :=
  (∀ x, valid b x → f x ∈ vs) ∧
  (∀ x y, adj b x y → r (f x) (f y)=true) ∧
  ∀ x, valid b x → ∀ v ∈ vs, r (f x) v=true → ∃ y, adj b x y ∧ f y=v
def iso (b : Nat) (vs : List Nat) (r : Nat → Nat → Bool) (f : Vertex → Nat) :=
  (∀ x, valid b x → f x ∈ vs) ∧ (∀ v ∈ vs, ∃ x, valid b x ∧ f x=v) ∧
  (∀ x y, valid b x → valid b y → f x=f y → x=y) ∧
  ∀ x y, valid b x → valid b y → (adj b x y ↔ r (f x) (f y)=true)
theorem listedVertex {b x} (h : x ∈ vertices b) : valid b x := by
  obtain ⟨i,hi,hm⟩ := List.mem_bind.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  exact ⟨List.mem_range.mp hi,List.mem_range.mp hj⟩
theorem covering (b : Nat) (hb : 2≤b) (vs : List Nat) (r : Nat → Nat → Bool)
    (hd : vs.Nodup) (hn : vs.length=(vertices b).length) (hc : targetConnected vs r)
    (f : Vertex → Nat) : cover b vs r f ↔ iso b vs r f := by
  constructor
  · rintro ⟨map,edge,onto⟩
    have h0 : valid b (0,0) := ⟨by change 0<b; omega,by simp [size,mid]⟩
    have all : ∀ v ∈ vs, ∃ x, valid b x ∧ f x=v := by
      refine hc (fun v => ∃ x, valid b x ∧ f x=v) ⟨_,map _ h0,_,h0,rfl⟩ ?_
      rintro _ _ ⟨x,hx,rfl⟩ v hv h
      obtain ⟨y,hy,he⟩ := onto _ hx v hv h
      exact ⟨y,hy.2.1,he⟩
    have nd : ((vertices b).map f).Nodup := by
      apply tight vs _ hd _ (by rw [List.length_map,hn])
      intro v hv
      obtain ⟨x,hx,he⟩ := all v hv
      exact List.mem_map.mpr ⟨x,enumerated hx,he⟩
    have inj (x y) (hx : valid b x) (hy : valid b y) :=
      injMap _ f nd x y (enumerated hx) (enumerated hy)
    refine ⟨map,all,inj,fun x y hx hy => ⟨edge x y,?_⟩⟩
    intro h
    obtain ⟨z,hz,he⟩ := onto _ hx _ (map _ hy) h
    exact inj z y hz.2.1 hy he ▸ hz
  · rintro ⟨map,all,_,eq⟩
    refine ⟨map,fun x y h => (eq x y h.1 h.2.1).mp h,?_⟩
    intro x hx v hv h
    obtain ⟨y,hy,rfl⟩ := all v hv
    exact ⟨y,(eq _ _ hx hy).mpr h,rfl⟩
end Recognition
