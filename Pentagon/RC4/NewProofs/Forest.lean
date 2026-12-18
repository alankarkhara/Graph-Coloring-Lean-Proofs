import Eliminate
namespace Grid.Cut
open Node
set_option maxHeartbeats 3000000
noncomputable def link (t : Nat) (a b : Node) : Nat :=
  @ite Nat (WN t a b) (Classical.propDecidable _) 1 0
noncomputable def degreeIn (t : Nat) (a : Node) : List Node → Nat
| [] => 0
| b::l => link t a b + degreeIn t a l
noncomputable def inside (t : Nat) : List Node → Nat
| [] => 0
| a::l => degreeIn t a l + inside t l
variable {t : Nat}
theorem one (t : Nat) (a b : Node) : link t a b ≤ 1 := by
  unfold link; split <;> omega
theorem yes {a b : Node} (h : link t a b = 1) : WN t a b := by
  unfold link at h; split at h <;> simp_all
theorem rev (g : Geometry t) (a b : Node) : link t a b = link t b a := by
  unfold link; split <;> split <;> first | rfl | exact False.elim (by apply_assumption; apply g.symmetric; assumption)
theorem tri (g : Geometry t) {a b c : Node} (ha : liveN t a) (hb : liveN t b)
    (hc : liveN t c) (d : [a,b,c].Nodup) :
    link t a b + link t a c + link t b c ≤ 2 := by
  have := one t a b
  have u := one t a c
  have v := one t b c
  apply Classical.byContradiction
  intro h
  exact g.no3 _ _ _ ha hb hc (yes (by omega)) (yes (by omega)) (g.symmetric _ _ (yes (by omega))) d
theorem quad (g : Geometry t) {a b c d : Node} (ha : liveN t a) (hb : liveN t b)
    (hc : liveN t c) (hd : liveN t d) (n : [a,b,c,d].Nodup) :
    link t a b + link t b c + link t c d + link t a d ≤ 3 := by
  have u := one t a b
  have v := one t b c
  have w := one t c d
  have z := one t a d
  apply Classical.byContradiction
  intro h
  exact g.no4 _ _ _ _ ha hb hc hd (yes (by omega)) (yes (by omega)) (yes (by omega))
    (g.symmetric _ _ (yes (by omega))) n
theorem six (a b c d e f : Nat) (ha : a≤1) (hb : b≤1) (_hc : c≤1)
    (_hd : d≤1) (_he : e≤1) (hf : f≤1)
    (u : a+b+d≤2) (v : a+c+e≤2) (w : b+c+f≤2) (z : d+e+f≤2)
    (i : a+d+f+c≤3) (j : a+e+f+b≤3) (k : b+d+e+c≤3) :
    a+b+c+d+e+f≤3 := by
  by_cases x : a=0 <;> by_cases y : b=0 <;> by_cases q : c=0 <;> omega
theorem forest (g : Geometry t) (l : List Node) (nd : l.Nodup)
    (lv : ∀ x ∈ l, liveN t x) (size : l.length≤4) : inside t l ≤ l.length-1 := by
  match l with
  | [] => simp [inside]
  | [_] => simp [inside,degreeIn]
  | [a,b] => simpa [inside,degreeIn] using one t a b
  | [a,b,c] =>
    have h := tri g (lv a (by simp)) (lv b (by simp)) (lv c (by simp)) nd
    simp [inside,degreeIn]; omega
  | [a,b,c,d] =>
    have A := lv a (by simp)
    have B := lv b (by simp)
    have C := lv c (by simp)
    have D := lv d (by simp)
    have u := tri g A B C (by simp_all)
    have v := tri g A B D (by simp_all)
    have w := tri g A C D (by simp_all)
    have z := tri g B C D (by simp_all)
    have i := quad g A B C D nd
    have j := quad g A B D C (by simp at nd ⊢; simp_all [ne_comm])
    have k := quad g A C B D (by simp at nd ⊢; simp_all [ne_comm])
    rw [rev g d c] at j
    rw [rev g c b] at k
    have h := six _ _ _ _ _ _ (one t a b) (one t a c) (one t a d) (one t b c)
      (one t b d) (one t c d) u v w z i j k
    simp [inside,degreeIn]; omega
  | _::_::_::_::_::_ => simp at size
def original (z : Nat × Nat) := base (hor z.1 z.2)
theorem originalLive {r x : Nat} (hr : r≤6*t) (hx : x≤6*t+4) : liveN t (original (r,x)) := by
  change live t (hor r x)
  unfold hor; split <;> simp [live] <;> omega
theorem fewForest {b : Node → Bool} {c : Edges} (ht : 0<t) (h : Covers t b c)
    (small : c.length ≤ 4) :
    ∃ v : Bool, ∃ S : List (Nat × Nat), S.Nodup ∧ S.length ≤ 4 ∧
      (∀ r x, (r,x) ∈ S ↔ Exceptional t b v r x) ∧
      inside t (S.map original) ≤ S.length-1 := by
  obtain ⟨v,S,d,k,m⟩ := few ht h small
  refine ⟨v,S,d,k,m,?_⟩
  have nd := ndImage S original d (by
    rintro ⟨r,x⟩ _ ⟨s,y⟩ _ e
    simp [original,horizEq] at e
    exact Prod.ext e.2 e.1)
  have lv : ∀ a ∈ S.map original, liveN t a := by
    intro a ha
    obtain ⟨⟨r,x⟩,u,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,j,_⟩ := (m r x).mp u
    exact originalLive i j
  simpa using forest (geometry t ht) _ nd lv (by simpa using k)
#print axioms fewForest
end Grid.Cut
