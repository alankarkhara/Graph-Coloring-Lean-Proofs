import Graph
namespace Layout
open Chain Cut Rank
inductive Reach (b : Nat) : Vertex → Vertex → Prop
 | refl (x) : Reach b x x
 | step {x y} : adj b x y → Reach b x y
 | trans {x y z} : Reach b x y → Reach b y z → Reach b x z
theorem reversePath {b x y} (h : Reach b x y) : Reach b y x := by
  induction h with
  | refl => exact .refl _
  | step h => exact .step (flip h)
  | trans _ _ ih ik => exact .trans ik ih
set_option maxHeartbeats 4000000
theorem withinBlock {b i j : Nat} (hi : i<b) (hj : j<size (mid b i)) :
    Reach b (i,0) (i,j) := by
  have extend {u v : Nat} (hu : Reach b (i,0) (i,u)) (x : u<size (mid b i))
      (y : v<size (mid b i)) (h : Internal (mid b i) u v) : Reach b (i,0) (i,v) :=
    .trans hu (.step ⟨⟨hi,x⟩,⟨hi,y⟩,Or.inl ⟨rfl,h⟩⟩)
  have t0 : Reach b (i,0) (i,0) := .refl _
  cases hm : mid b i <;> rw [hm] at hj extend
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
theorem rootPath (b i : Nat) (hi : i<b) : Reach b (0,0) (i,0) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    have hn : i<b := by omega
    have hs : start i<size (mid b i) := by unfold start size; split <;> split <;> decide
    have hz : 0<size (mid b (i+1)) := by unfold size; split <;> decide
    exact .trans (.trans (ih hn) (withinBlock hn hs))
      (.step ⟨⟨hn,hs⟩,⟨hi,hz⟩,Or.inr (Or.inl ⟨0,by decide,rfl,rfl,rfl⟩)⟩)
theorem connected {b : Nat} {x y : Vertex} (hx : valid b x) (hy : valid b y) : Reach b x y :=
  .trans (reversePath (.trans (rootPath b x.1 hx.1) (withinBlock hx.1 hx.2)))
    (.trans (rootPath b y.1 hy.1) (withinBlock hy.1 hy.2))
theorem order (b : Nat) (hb : 2≤b) : sum (fun i => size (mid b i)) b = 30*b-12 := by
  have pref (n : Nat) (hn : n+1<b) :
      sum (fun i => size (mid b i)) (n+1)=24+30*n := by
    induction n with
    | zero => simp [sum,mid,size]
    | succ n ih =>
      rw [sum,ih (by omega)]
      simp [mid,size,hn]
      omega
  have h := pref (b-2) (by omega)
  rw [show b-2+1=b-1 by omega] at h
  have he : sum (fun i => size (mid b i)) b =
      sum (fun i => size (mid b i)) (b-1) + size (mid b (b-1)) := by
    cases b with
    | zero => omega
    | succ n => rfl
  rw [he,h]
  simp [mid,size,show b-1+1=b by omega]
  omega
#print axioms connected
end Layout
