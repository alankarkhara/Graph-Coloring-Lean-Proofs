import Sharp
import BlockSpace
namespace BlockGeometry
open Rank Cut
inductive Path (m : Bool) : Nat → Nat → Prop
 | refl (x) : Path m x x
 | step {x y} : Internal m x y → Path m x y
 | trans {x y z} : Path m x y → Path m y z → Path m x z
theorem reverse {m x y} (h : Path m x y) : Path m y x := by
  induction h with
  | refl => exact .refl _
  | step h => exact .step (Or.symm h)
  | trans _ _ ih ik => exact .trans ik ih
set_option maxHeartbeats 4000000
theorem root (m : Bool) (j : Nat) (hj : j<size m) : Path m 0 j := by
  have extend {u v : Nat} (hu : Path m 0 u) (_x : u<size m)
      (_y : v<size m) (h : Internal m u v) : Path m 0 v := .trans hu (.step h)
  have t0 : Path m 0 0 := .refl _
  cases m
  · change j<24 at hj
    have t1 := extend (v:=1) t0 (by decide) (by decide) (by decide)
    have t10 := extend (v:=10) t0 (by decide) (by decide) (by decide)
    have t2 := extend (v:=2) t1 (by decide) (by decide) (by decide)
    have t11 := extend (v:=11) t1 (by decide) (by decide) (by decide)
    have t18 := extend (v:=18) t10 (by decide) (by decide) (by decide)
    have t3 := extend (v:=3) t2 (by decide) (by decide) (by decide)
    have t22 := extend (v:=22) t11 (by decide) (by decide) (by decide)
    have t20 := extend (v:=20) t18 (by decide) (by decide) (by decide)
    have t17 := extend (v:=17) t3 (by decide) (by decide) (by decide)
    have t16 := extend (v:=16) t22 (by decide) (by decide) (by decide)
    have t4 := extend (v:=4) t20 (by decide) (by decide) (by decide)
    have t9 := extend (v:=9) t20 (by decide) (by decide) (by decide)
    have t19 := extend (v:=19) t17 (by decide) (by decide) (by decide)
    have t6 := extend (v:=6) t9 (by decide) (by decide) (by decide)
    have t14 := extend (v:=14) t9 (by decide) (by decide) (by decide)
    have t15 := extend (v:=15) t9 (by decide) (by decide) (by decide)
    have t7 := extend (v:=7) t15 (by decide) (by decide) (by decide)
    have t23 := extend (v:=23) t7 (by decide) (by decide) (by decide)
    have t5 := extend (v:=5) t23 (by decide) (by decide) (by decide)
    have t12 := extend (v:=12) t23 (by decide) (by decide) (by decide)
    have t8 := extend (v:=8) t12 (by decide) (by decide) (by decide)
    have t21 := extend (v:=21) t8 (by decide) (by decide) (by decide)
    have t13 := extend (v:=13) t21 (by decide) (by decide) (by decide)
    have hjj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 := by omega
    rcases hjj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · change j<30 at hj
    have t1 := extend (v:=1) t0 (by decide) (by decide) (by decide)
    have t25 := extend (v:=25) t0 (by decide) (by decide) (by decide)
    have t2 := extend (v:=2) t1 (by decide) (by decide) (by decide)
    have t11 := extend (v:=11) t25 (by decide) (by decide) (by decide)
    have t3 := extend (v:=3) t2 (by decide) (by decide) (by decide)
    have t10 := extend (v:=10) t11 (by decide) (by decide) (by decide)
    have t15 := extend (v:=15) t10 (by decide) (by decide) (by decide)
    have t14 := extend (v:=14) t15 (by decide) (by decide) (by decide)
    have t20 := extend (v:=20) t14 (by decide) (by decide) (by decide)
    have t8 := extend (v:=8) t20 (by decide) (by decide) (by decide)
    have t17 := extend (v:=17) t20 (by decide) (by decide) (by decide)
    have t9 := extend (v:=9) t8 (by decide) (by decide) (by decide)
    have t13 := extend (v:=13) t17 (by decide) (by decide) (by decide)
    have t21 := extend (v:=21) t17 (by decide) (by decide) (by decide)
    have t29 := extend (v:=29) t9 (by decide) (by decide) (by decide)
    have t6 := extend (v:=6) t29 (by decide) (by decide) (by decide)
    have t28 := extend (v:=28) t29 (by decide) (by decide) (by decide)
    have t26 := extend (v:=26) t28 (by decide) (by decide) (by decide)
    have t5 := extend (v:=5) t26 (by decide) (by decide) (by decide)
    have t24 := extend (v:=24) t26 (by decide) (by decide) (by decide)
    have t4 := extend (v:=4) t5 (by decide) (by decide) (by decide)
    have t16 := extend (v:=16) t5 (by decide) (by decide) (by decide)
    have t12 := extend (v:=12) t16 (by decide) (by decide) (by decide)
    have t18 := extend (v:=18) t16 (by decide) (by decide) (by decide)
    have t19 := extend (v:=19) t16 (by decide) (by decide) (by decide)
    have t7 := extend (v:=7) t18 (by decide) (by decide) (by decide)
    have t23 := extend (v:=23) t19 (by decide) (by decide) (by decide)
    have t27 := extend (v:=27) t23 (by decide) (by decide) (by decide)
    have t22 := extend (v:=22) t27 (by decide) (by decide) (by decide)
    have hjj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 := by omega
    rcases hjj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem connected (m : Bool) (u v : Nat) (hu : u<size m) (hv : v<size m) :
    Path m u v := .trans (reverse (root m u hu)) (root m v hv)
theorem girth (m : Bool) :
    (∃ q, Basis.valid5 (Internal m) q) ∧
    (∀ a c d, Internal m a c → Internal m c d → ¬Internal m d a) ∧
    (∀ a c d e, Internal m a c → Internal m c d → Internal m d e → Internal m e a →
      a=d ∨ c=e) := by
  have le (i) (hi : i<size m) : i<30 := by unfold size at hi; split at hi <;> omega
  refine ⟨?_,?_,?_⟩
  · cases m
    · exact ⟨(13,16,22,17,21),by unfold Basis.valid5; decide⟩
    · exact ⟨(0,21,22,27,25),by unfold Basis.valid5; decide⟩
  · intro a c d h k
    exact (Layout.inside m ⟨a,le _ (Layout.labels h).1⟩ ⟨c,le _ (Layout.labels h).2⟩
      ⟨d,le _ (Layout.labels k).2⟩ h k).1
  · intro a c d e h k p r
    have he := (Layout.inside m ⟨a,le _ (Layout.labels h).1⟩ ⟨c,le _ (Layout.labels h).2⟩
      ⟨d,le _ (Layout.labels k).2⟩ h k).2 ⟨e,le _ (Layout.labels p).2⟩ p r
    exact he.imp (congrArg Fin.val) (congrArg Fin.val)
#print axioms connected
#print axioms girth
end BlockGeometry
