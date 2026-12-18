import Overlap
namespace Red
set_option maxHeartbeats 1800000
variable {g : Graph} {A B S T U : L}
def Low (g : Graph) (S : L) (x : Nat) := (inter (g.nb x) S).length ≤ 2
inductive Eligible (g : Graph) (S : L) : L → Prop where
 | one (x : Nat) (h : Low g S x) : Eligible g S [x]
 | block {A : L} (a : Block g A) : Eligible g S A
inductive Step (g : Graph) : L → L → Prop where
 | del (S A : L) (sub : A ⊆ S) (h : Eligible g S A) : Step g S (diff S A)
inductive Path (g : Graph) : L → L → Prop where
 | refl (S : L) : Path g S S
 | next {S T U : L} (h : Step g S T) (p : Path g T U) : Path g S U
theorem decr (h : Step g S T) : T.length < S.length := by
  cases h with
  | del A sub e =>
    have ne : 0<A.length := by
      cases e with
      | one => simp
      | block a => rw [size a]; decide
    obtain ⟨x,hx⟩ : ∃ x, x ∈ A := by cases A with | nil => simp at ne | cons a l => exact ⟨a,by simp⟩
    have := List.length_pos_of_mem (memI.mpr ⟨sub hx,hx⟩)
    have := splitLen S A
    omega
theorem Path.chain (p : Path g S T) (q : Path g T U) : Path g S U := by
  induction p with
  | refl => exact q
  | next h _ ih => exact .next h (ih q)
theorem lowSub {x : Nat} (h : Low g S x) (sub : T ⊆ S) : Low g T x := by
  apply Nat.le_trans _ h
  apply filtMono
  intro i _
  simp [inside]
  exact fun hi => sub hi
theorem diffSub (S A : L) : diff S A ⊆ S := fun _ h => (memD.mp h).1
theorem orderDiff (S A B : L) : diff (diff S A) B = diff (diff S B) A := by
  unfold diff
  rw [List.filter_filter,List.filter_filter]
  apply List.filter_congr
  simp [and_comm]
theorem dropDiff (S A B : L) : diff (diff S A) (diff B A) = diff (diff S A) B := by
  apply List.filter_congr
  intro x hx
  simp [out,(memD.mp hx).2]
theorem peel (h : ∀ x ∈ A, Low g S x) : Path g S (diff S A) := by
  induction A generalizing S with
  | nil => rw [show diff S [] = S from List.filter_eq_self.mpr (by simp [out])]; exact .refl _
  | cons x l ih =>
    by_cases hx : x ∈ S
    · have eq : diff S (x::l) = diff (diff S [x]) l := by
        unfold diff
        rw [List.filter_filter]
        apply List.filter_congr
        simp [out,Bool.and_comm]
      rw [eq]
      exact .next (.del S [x] (by simpa using hx) (.one x (h x (by simp))))
        (ih fun y hy => lowSub (h y (by simp [hy])) (diffSub _ _))
    · have eq : diff S (x::l) = diff S l := by
        apply List.filter_congr
        intro y hy
        have ne : y ≠ x := by intro e; subst y; contradiction
        simp [out,ne]
      rw [eq]
      exact ih fun y hy => h y (by simp [hy])
theorem deg (i : Nat) (hi : i ∈ labels) : 3 ≤ (adj i).length ∧
    (adj i).length ≤ 4 ∧ (i<6 ∨ (adj i).length=4) := by
  have t := List.all_eq_true.mp data.2.2.2 i hi
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at t
  exact ⟨t.1.1.1.1,t.1.1.1.2,t.2⟩
theorem high (a : Block g A) {x : Nat} (hx : x ∈ A) : 3 ≤ (inter (g.nb x) A).length := by
  rw [a.image] at hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  rw [(a.rows i hi).length_eq,List.length_map]
  exact (deg _ hi).1
theorem few {x : Nat} (hx : x ∈ A) (h : A.length ≤ 2) : (inter (g.nb x) A).length ≤ 1 := by
  have z := g.loop x
  have nd := ndI (g.nd x) A
  have sub : ∀ y ∈ inter (g.nb x) A, y ∈ A ∧ y ≠ x := by
    intro y hy
    exact ⟨(memI.mp hy).2, fun e => z (e ▸ (memI.mp hy).1)⟩
  generalize inter (g.nb x) A = r at *
  match r with
  | [] | [_] => simp
  | y::w::l =>
    have m := sub y (by simp)
    have n := sub w (by simp)
    have ne : y ≠ w := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    match A with
    | [] => contradiction
    | [_] | [_,_] =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx m n
      rcases m with ⟨my,ny⟩; rcases n with ⟨mw,nw⟩; first | (rcases hx with a|a <;> rcases my with b|b <;> rcases mw with c|c <;> omega) | omega
    | _::_::_::_ => simp at h
theorem lowAfter (a : Block g A) (h : (diff A B).length ≤ 2) {x : Nat} (hx : x ∈ diff A B) :
    Low g (diff S B) x := by
  have k := few (g:=g) hx h
  have m := high a (memD.mp hx).1
  have t := splitLen (inter (g.nb x) A) B
  have u : diff (inter (g.nb x) A) B = inter (g.nb x) (diff A B) := by
    unfold diff inter
    rw [List.filter_filter]
    apply List.filter_congr
    simp [out,inside,Bool.and_comm]
  rw [u] at t
  have v : (inter (inter (g.nb x) A) B).length ≤ (inter (g.nb x) B).length := by
    unfold inter
    rw [List.filter_filter]
    apply filtMono
    simp
    intros; assumption
  have := splitLen (g.nb x) B
  have := g.four x
  have q : (inter (g.nb x) (diff S B)).length ≤ (diff (g.nb x) B).length := by
    apply filtMono
    simp [inside,out]
  unfold Low
  omega
theorem commute (sa : A ⊆ S) (ea : Eligible g S A) (eb : Eligible g S B) :
    Path g (diff S B) (diff (diff S B) A) := by
  cases ea with
  | one x h =>
    apply peel
    intro y hy
    rw [List.eq_of_mem_singleton hy]
    exact lowSub h (diffSub _ _)
  | block a =>
    by_cases c : ∃ x, x ∈ A ∧ x ∈ B
    · obtain ⟨x,xa,xb⟩ := c
      rw [←dropDiff]
      apply peel
      cases eb with
      | one y h =>
        rw [←List.eq_of_mem_singleton xb] at h
        have low : Low g A x := lowSub h sa
        have := high a xa
        unfold Low at low
        omega
      | block b => exact fun _ h => lowAfter a (overlap a b xa xb).1 h
    · have sub : A ⊆ diff S B := fun x hx => memD.mpr ⟨sa hx,fun hb => c ⟨x,hx,hb⟩⟩
      exact .next (.del _ _ sub (.block a)) (.refl _)
theorem join (h : Step g S T) (k : Step g S U) : ∃ W, Path g T W ∧ Path g U W := by
  cases h with
  | del A sa ea =>
    cases k with
    | del B sb eb =>
      refine ⟨_,commute sb eb ea,?_⟩
      rw [orderDiff]
      exact commute sa ea eb
def Terminal (g : Graph) (S : L) := ∀ T, ¬Step g S T
def Ends (g : Graph) (S T : L) := Path g S T ∧ Terminal g T
theorem existsEnd (g : Graph) (S : L) : ∃ T, Ends g S T := by
  by_cases ex : ∃ U, Step g S U
  · obtain ⟨U,h⟩ := ex
    have := decr h
    obtain ⟨T,p,t⟩ := existsEnd g U
    exact ⟨T,.next h p,t⟩
  · exact ⟨S,.refl S,fun T h => ex ⟨T,h⟩⟩
termination_by S.length
theorem unique {S T U : L} (e : Ends g S T) (f : Ends g S U) : T=U := by
  obtain ⟨p,et⟩ := e
  obtain ⟨q,eu⟩ := f
  cases p with
  | refl =>
    cases q with
    | refl => rfl
    | next h _ => exact False.elim (et _ h)
  | next h p =>
    cases q with
    | refl => exact False.elim (eu _ h)
    | next k q =>
      obtain ⟨W,r,s⟩ := join h k
      obtain ⟨Z,z,ez⟩ := existsEnd g W
      have _dh := decr h
      have _dk := decr k
      exact (unique ⟨p,et⟩ ⟨r.chain z,ez⟩).trans (unique ⟨q,eu⟩ ⟨s.chain z,ez⟩).symm
termination_by S.length
#print axioms unique
end Red
