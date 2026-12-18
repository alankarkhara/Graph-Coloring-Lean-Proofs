import Wide
namespace Five
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
abbrev Code := Array Nat
abbrev Index := Fin 5
def signature (c : Code) := Wide.qs.map (Wide.mark c)
def firsts : List Nat → List Code → List Code
| [],r => r
| i::l,r =>
  let c := Wide.pool i
  firsts l (if r.any (fun z => signature z == signature c) then r else c::r)
def nums := List.range 5
def passes (w ids : List Nat) :=
  let l := firsts ids []
  nums.all fun i => Wide.ok w l[i]! && nums.all fun j => i==j || signature l[i]! != signature l[j]!
theorem all : ((Wide.words 6).zip Wide.picks).all (fun v => passes v.1 v.2) = true := by native_decide
theorem choices (w : List Nat) (hw : w.length=6) (h : ∀ i ∈ w, i<3) :
    ∃ f : Index → Code, (∀ i, Wide.ok w (f i) = true) ∧
      ∀ i j, signature (f i) = signature (f j) → i=j := by
  obtain ⟨a,b,_⟩ := Wide.cases729
  have z := Wide.covers w h
  rw [hw] at z
  obtain ⟨l,hl⟩ := Wide.paired _ _ (a.trans b.symm) _ z
  have m := List.all_eq_true.mp all _ hl
  unfold passes at m
  simp only [List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at m
  refine ⟨fun i => (firsts l [])[i.val]!,fun i => (m _ (List.mem_range.mpr i.isLt)).1,?_⟩
  intro i j eq
  exact Fin.ext (((m _ (List.mem_range.mpr i.isLt)).2 _ (List.mem_range.mpr j.isLt)).resolve_right (fun ne => ne eq))
end Five
