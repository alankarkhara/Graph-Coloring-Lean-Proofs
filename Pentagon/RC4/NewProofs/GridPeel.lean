import Color
namespace Red
set_option maxHeartbeats 1500000
variable {g : Graph} {S T : L}
theorem nilTerm (g : Graph) : Terminal g [] := by
  intro T h
  have := decr h
  simp at this
theorem vacant (p : Path g S []) : (∀ T, Ends g S T → T=[]) ∧ ∃ c, Proper g S c := by
  obtain ⟨d,h,_⟩ := extension p (fun _ => 0) (by simp [Proper])
  exact ⟨fun _ e => unique e ⟨p,nilTerm _⟩,d,h⟩
theorem minimum (S : L) (w : Nat → Nat) (ne : S ≠ []) :
    ∃ x ∈ S, ∀ y ∈ S, w x ≤ w y := by
  induction S with
  | nil => contradiction
  | cons x l ih =>
    by_cases e : l = []
    · exact ⟨x,by simp,by simp [e]⟩
    obtain ⟨z,hz,k⟩ := ih e
    by_cases u : w x ≤ w z
    · refine ⟨x,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact Nat.le_refl _
      · exact Nat.le_trans u (k y h)
    · refine ⟨z,by simp [hz],?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · omega
      · exact k y h
theorem atMostTwo {l : L} (nd : l.Nodup) (P : Nat → Prop)
    (h : ∀ x y, x ∈ l → y ∈ l → (P x ↔ P y) → x=y) : l.length ≤ 2 := by
  match l with
  | [] | [_] | [_,_] => simp
  | a::b::c::r =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    have ab := mt (h a b (by simp) (by simp)) nd.1.1
    have ac := mt (h a c (by simp) (by simp)) nd.1.2.1
    have bc := mt (h b c (by simp) (by simp)) nd.2.1.1
    by_cases u : P a <;> by_cases v : P b <;> by_cases w : P c <;> simp_all
def GridEdges (g : Graph) (S : L) (x y : Nat → Nat) :=
  (∀ a ∈ S, ∀ b ∈ S, x a=x b → y a=y b → a=b) ∧
  (∀ a ∈ S, ∀ b ∈ S, b ∈ g.nb a →
    (x a=x b ∧ (y a+1=y b ∨ y b+1=y a)) ∨ (y a=y b ∧ (x a+1=x b ∨ x b+1=x a)))
theorem rectangular {S : L} {x y : Nat → Nat} (h : GridEdges g S x y) : Path g S [] := by
  by_cases ne : S=[]
  · rw [ne]; exact .refl _
  obtain ⟨a,ha,k⟩ := minimum S (fun v => x v + y v) ne
  have small : Low g S a := by
    apply atMostTwo (ndI (g.nd a) S) (fun b => x b = x a)
    intro b c hb hc e
    obtain ⟨eb,sb⟩ := memI.mp hb
    obtain ⟨ec,sc⟩ := memI.mp hc
    have := k b sb
    have := k c sc
    have := h.2 a ha b sb eb
    have := h.2 a ha c sc ec
    apply h.1 b sb c sc <;> omega
  have st := Step.del S [a] (by simpa using ha) (.one a small)
  have _decrease := decr st
  refine .next st (rectangular (x:=x) (y:=y) ⟨?_,?_⟩)
  · exact fun b hb c hc => h.1 b (diffSub _ _ hb) c (diffSub _ _ hc)
  · exact fun b hb c hc => h.2 b (diffSub _ _ hb) c (diffSub _ _ hc)
termination_by S.length
def strip : L → List L → L
| s,[] => s
| s,b::bs => strip (diff s b) bs
inductive Placed (g : Graph) : L → List L → Prop where
| nil (S : L) : Placed g S []
| cons {S A : L} {bs : List L} (sub : A ⊆ S) (a : Block g A)
    (rest : Placed g (diff S A) bs) : Placed g S (A::bs)
theorem stripPath {bs : List L} (p : Placed g S bs) : Path g S (strip S bs) := by
  induction p with
  | nil => exact .refl _
  | cons sub a _ ih => exact .next (.del _ _ sub (.block a)) ih
theorem gridEmpty {bs : List L} (p : Placed g S bs) (subs : L) (x y : Nat → Nat)
    (ends : ∀ v ∈ subs, ∃ a b, ∀ u ∈ inter (g.nb v) (strip S bs), u=a ∨ u=b)
    (unitGrid : GridEdges g (diff (strip S bs) subs) x y) :
    (∀ T, Ends g S T → T=[]) ∧ ∃ c, Proper g S c := by
  have low : ∀ v ∈ subs, Low g (strip S bs) v := by
    intro v hv
    obtain ⟨a,b,k⟩ := ends v hv
    apply atMostTwo (ndI (g.nd v) _) (fun u => u=a)
    intro u w hu hw e
    have := k u hu
    have := k w hw
    omega
  exact vacant ((stripPath p).chain ((peel low).chain (rectangular unitGrid)))
#print axioms gridEmpty
end Red
