import Schedule
namespace Red
set_option maxHeartbeats 2500000
variable {g : Graph} {S T : L}
-- Each step stores one deletion record. Reversing a record is one bounded operation
-- on at most 24 vertices, their incident edges, and a fixed extension table.
inductive Records (g : Graph) : L → L → Nat → Prop where
| done (S) : Records g S S 0
| push {S U T k} (h : Step g S U) (p : Records g U T k) : Records g S T (k+1)
theorem record (h : Path g S T) : ∃ k, Records g S T k := by
  induction h with
  | refl => exact ⟨_,.done _⟩
  | next s _ ih =>
    obtain ⟨k,p⟩ := ih
    exact ⟨k+1,.push s p⟩
theorem replay {k : Nat} (p : Records g S T k) :
    k+T.length ≤ S.length ∧ ∀ c, Proper g T c → ∃ d, Proper g S d ∧ ∀ x ∈ T, d x=c x := by
  induction p with
  | done => exact ⟨by simp,fun c h => ⟨c,h,fun _ _ => rfl⟩⟩
  | push h r ih =>
    have sub {s u : L} {n : Nat} (a : Records g s u n) : u ⊆ s := by
      induction a with
      | done => exact fun _ e => e
      | push st _ m => exact fun _ e => (Path.next st (.refl _)).sub (m e)
    have t := decr h
    refine ⟨by omega,?_⟩
    intro c hc
    obtain ⟨a,ha,ea⟩ := ih.2 c hc
    obtain ⟨d,hd,ed⟩ := restore h a ha
    exact ⟨d,hd,fun x hx => (ed x (sub r hx)).trans (ea x hx)⟩
def Verified (g : Graph) (S T : L) (visits : Nat) :=
  Ends g S T ∧ (∀ U, Ends g S U → U=T) ∧
  ((∃ c, Proper g S c) ↔ ∃ c, Proper g T c) ∧
  ∃ k, Records g S T k ∧ probes g S + visits + k ≤ S.length*(85^24+7) ∧
    ∀ c, Proper g T c → ∃ d, Proper g S d ∧ ∀ x ∈ T, d x=c x
theorem theoremNine (g : Graph) (S : L) : Verified g S (residual g S).1 (residual g S).2 := by
  obtain ⟨e,h⟩ := schedule g S
  obtain ⟨k,p⟩ := record e.1
  obtain ⟨b,r⟩ := replay p
  refine ⟨e,fun _ z => unique z e,⟨?_,?_⟩,k,p,?_,r⟩
  · rintro ⟨c,hc⟩
    exact ⟨c,fun x hx y hy => hc _ (e.1.sub hx) _ (e.1.sub hy)⟩
  · rintro ⟨c,hc⟩
    obtain ⟨d,hd,_⟩ := r c hc
    exact ⟨d,hd⟩
  · rw [show 85^24+7=85^24+6+1 by rfl,Nat.mul_add S.length _ 1,Nat.mul_one]
    omega
theorem linkedApplication (g : Graph) (S : L) {bs : List L}
    (p : Placed g S bs) (subs : L) (x y : Nat → Nat)
    (ends : ∀ v ∈ subs, ∃ a b, ∀ u ∈ inter (g.nb v) (strip S bs), u=a ∨ u=b)
    (unitGrid : GridEdges g (diff (strip S bs) subs) x y) :
    (residual g S).1=[] ∧ Verified g S [] (residual g S).2 ∧ ∃ c, Proper g S c := by
  obtain ⟨m,h⟩ := gridEmpty p subs x y ends unitGrid
  have eq := m _ (schedule g S).1
  exact ⟨eq,by simpa only [eq] using theoremNine g S,h⟩
#print axioms theoremNine
#print axioms linkedApplication
end Red
