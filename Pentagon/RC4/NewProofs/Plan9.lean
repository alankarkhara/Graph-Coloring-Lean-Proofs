import Theorem8
namespace Red
set_option maxHeartbeats 2500000
abbrev Plan := List L
inductive ValidPlan (g : Graph) : L → L → Plan → Prop where
| stop (S : L) : ValidPlan g S S []
| push {S T A : L} {l : Plan} (sub : A ⊆ S) (e : Eligible g S A)
    (k : ValidPlan g (diff S A) T l) : ValidPlan g S T (A::l)
variable {g : Graph} {S T U : L} {l r : Plan}
theorem appendPlans (a : ValidPlan g S T l) (b : ValidPlan g T U r) :
    ValidPlan g S U (l++r) := by
  induction a with
  | stop => exact b
  | push s e _ ih => exact .push s e (ih b)
def scanPlan (g : Graph) (S : L) : L → Plan
| [] => []
| x::xs => match first g S x with
  | none => scanPlan g S xs
  | some f => labels.map f :: scanPlan g (diff S (labels.map f)) xs
theorem scanValid (g : Graph) (S xs : L) : ValidPlan g S (run g S xs) (scanPlan g S xs) := by
  induction xs generalizing S with
  | nil => exact .stop _
  | cons x xs ih =>
    rw [run,scanPlan]
    cases h : first g S x with
    | none => exact ih _
    | some f =>
      have k := List.find?_some h
      simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,inside] at k
      exact .push (fun _ hx => k.1.2 _ hx) (.block ⟨f,rfl,k.1.1.2,k.2⟩) (ih _)
def popPlan (g : Graph) (S q : L) : Plan :=
  match q with
  | [] => []
  | x::xs => if _h : active g S x then [x]::popPlan g (diff S [x]) (g.nb x ++ xs)
    else popPlan g S xs
termination_by potential S q
decreasing_by
  · apply fuel; assumption
  · simp [potential]
theorem popValid (g : Graph) (S q : L) : ValidPlan g S (loop g S q).1 (popPlan g S q) := by
  cases q with
  | nil => rw [loop,popPlan]; exact .stop _
  | cons x xs =>
    rw [loop,popPlan]
    by_cases h : active g S x=true
    · have _lt := fuel xs h
      have p := popValid g (diff S [x]) (g.nb x ++ xs)
      simp only [dif_pos h]
      exact .push (by simpa using (of_decide_eq_true h).1) (.one _ (of_decide_eq_true h).2) p
    · have _lt : potential S xs < potential S (x::xs) := by simp [potential]
      have p := popValid g S xs
      simp only [dif_neg h]
      exact p
termination_by potential S q
def plan (g : Graph) (S : L) := scanPlan g S S ++ popPlan g (run g S S) (run g S S)
theorem planned (g : Graph) (S : L) : ValidPlan g S (residual g S).1 (plan g S) :=
  appendPlans (scanValid g S S) (popValid _ _ _)
theorem planSize (p : ValidPlan g S T l) : l.length+T.length ≤ S.length ∧ T ⊆ S := by
  induction p with
  | stop => exact ⟨by simp,fun _ e => e⟩
  | push s e _ ih =>
    have := decr (.del _ _ s e)
    exact ⟨by rw [List.length_cons]; omega,fun _ h => (memD.mp (ih.2 h)).1⟩
def palette : L → List Color
| [] => [fun _ => 0]
| a::as => (palette as).bind (fun c => ([0,1,2] : List (Fin 3)).map (fun j x => if x=a then j else c x))
theorem paletteSize (A : L) : (palette A).length=3^A.length := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [palette,Grid.bindLength _ _ 3 (by intro _c; simp),ih,List.length_cons,Nat.pow_succ]
theorem paletteFull (A : L) (d : Color) : ∃ c ∈ palette A, ∀ x ∈ A, c x=d x := by
  induction A with
  | nil => exact ⟨fun _ => 0,by simp [palette]⟩
  | cons a A ih =>
    obtain ⟨c,m,h⟩ := ih
    have k : d a ∈ ([0,1,2] : List (Fin 3)) := by
      simp [Fin.ext_iff]; omega
    refine ⟨fun x => if x=a then d a else c x,List.mem_bind.mpr ⟨c,m,List.mem_map.mpr ⟨_,k,rfl⟩⟩,?_⟩
    intro x hx
    dsimp only
    split
    · subst x; rfl
    · rename_i e; exact h x ((List.mem_cons.mp hx).resolve_left e)
end Red
