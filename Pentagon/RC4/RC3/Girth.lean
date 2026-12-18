import Width
namespace Layout
open Rank Chain Cut
instance decInt (m : Bool) (u v : Nat) : Decidable (Internal m u v) := by
  unfold Internal
  infer_instance
theorem inside : ∀ m : Bool, ∀ a c d : Fin 30, Internal m a c → Internal m c d →
    ¬ Internal m d a ∧ ∀ e : Fin 30, Internal m d e → Internal m e a → a=d ∨ c=e := by
  native_decide
theorem interface : ∀ m n : Bool, ∀ i j : Fin 6,
    Internal m ((if m then 6 else 0)+i.val) ((if m then 6 else 0)+j.val) →
    ¬ Internal n (perm i) (perm j) := by native_decide
variable {b : Nat} {x y z t : Vertex}
theorem coarse (h : adj b x y) : edge x y :=
  h.2.2.imp (fun a => a.1) id
theorem flip (h : adj b x y) : adj b y x := by
  refine ⟨h.2.1,h.1,?_⟩
  rcases h.2.2 with ⟨he,hi⟩|h|h
  · exact Or.inl ⟨he.symm,by rw [← he]; exact Or.symm hi⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
theorem localEdge (h : adj b x y) (he : x.1=y.1) : Internal (mid b x.1) x.2 y.2 := by
  rcases h.2.2 with ha|⟨_,_,_,_,_⟩|⟨_,_,_,_,_⟩
  · exact ha.2
  all_goals omega
def label (h : valid b x) : Fin 30 :=
  ⟨x.2,by have hs := h.2; unfold size at hs; split at hs <;> omega⟩
theorem noTri (a : adj b x y) (c : adj b y z) (d : adj b z x)
    (p : x≠z) (q : y≠x) (r : z≠y) : False := by
  have h := nonconsecutive (coarse a) (coarse c) p
  have k := nonconsecutive (coarse c) (coarse d) q
  have l := nonconsecutive (coarse d) (coarse a) r
  have u := localEdge c (by omega)
  have v := localEdge d (by omega)
  rw [show y.1=x.1 by omega] at u
  rw [show z.1=x.1 by omega] at v
  exact (inside _ (label a.1) (label c.1) (label d.1) (localEdge a (by omega)) u).1 v
theorem opposite (a : adj b x y) (c : adj b y z) (d : adj b z t) (e : adj b t x)
    (h : x.1 < y.1) (k : y.1=z.1) (l : t.1=x.1) : False := by
  have f : cross x y := by
    rcases coarse a with hh|hh|⟨_,_,_,_,_⟩ <;> first | exact hh | omega
  have g : cross t z := by
    rcases coarse (flip d) with hh|hh|⟨_,_,_,_,_⟩ <;> first | exact hh | omega
  obtain ⟨i,hi,ui,_,vi⟩ := f
  obtain ⟨j,hj,uj,_,vj⟩ := g
  have hl := localEdge (flip e) l.symm
  have hr := localEdge c k
  have hy := c.1.1
  have hs : (if mid b x.1 then 6 else 0) = (if x.1=0 then 0 else 6) := by
    unfold mid
    by_cases hx : x.1=0
    · simp [hx]
    · simp [hx, show x.1+1<b by omega]
  rw [ui,uj,l,← hs] at hl
  rw [vi,vj] at hr
  exact interface _ _ ⟨i,hi⟩ ⟨j,hj⟩ hl hr
theorem noQuad (a : adj b x y) (c : adj b y z) (d : adj b z t) (e : adj b t x)
    (p : x≠z) (q : y≠t) : False := by
  have h := nonconsecutive (coarse a) (coarse c) p
  have k := nonconsecutive (coarse c) (coarse d) q
  have l := nonconsecutive (coarse d) (coarse e) (Ne.symm p)
  have m := nonconsecutive (coarse e) (coarse a) (Ne.symm q)
  rcases Nat.lt_trichotomy x.1 y.1 with u|u|u
  · exact opposite a c d e u (by omega) (by omega)
  · rcases Nat.lt_trichotomy y.1 z.1 with v|v|v
    · exact opposite c d e a v (by omega) (by omega)
    · have w : z.1=t.1 := by omega
      have hc := localEdge c v
      have hd := localEdge d w
      have he := localEdge e (by omega)
      rw [← u] at hc
      rw [← v,← u] at hd
      rw [← w,← v,← u] at he
      rcases (inside _ (label a.1) (label c.1) (label d.1) (localEdge a u) hc).2
        (label e.1) hd he with r|r
      · exact p (Prod.ext (by omega) (congrArg Fin.val r))
      · exact q (Prod.ext (by omega) (congrArg Fin.val r))
    · exact opposite (flip c) (flip a) (flip e) (flip d) v u.symm (by omega)
  · exact opposite (flip a) (flip e) (flip d) (flip c) u (by omega) (by omega)
#print axioms noQuad
end Layout
