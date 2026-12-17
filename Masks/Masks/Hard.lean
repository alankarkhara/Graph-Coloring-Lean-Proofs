import Std
namespace Hard
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000
abbrev C := Fin 15
abbrev A := Fin 4
abbrev Hue := Fin 3
def row (x : C) : List C := match x.val with
  | 0 => [1, 5, 6]
  | 1 => [0, 2, 6, 7]
  | 2 => [1, 3, 7, 8]
  | 3 => [2, 4, 8, 9]
  | 4 => [3, 5, 9]
  | 5 => [0, 4, 10, 13]
  | 6 => [0, 1, 11, 14]
  | 7 => [1, 2, 10, 12]
  | 8 => [2, 3, 11, 13]
  | 9 => [3, 4, 12, 14]
  | 10 => [5, 7, 12, 13]
  | 11 => [6, 8, 13, 14]
  | 12 => [7, 9, 10, 14]
  | 13 => [5, 8, 10, 11]
  | _ => [6, 9, 11, 12]
theorem sym : ∀ x y : C, y ∈ row x → x ∈ row y := by unfold row; decide
theorem rows : ∀ x : C, x ∉ row x ∧ (row x).Nodup ∧
    (row x).length = (if x = 0 ∨ x = 4 then 3 else 4) := by unfold row; decide
theorem common : ∀ x : C, ∀ y ∈ row x, ((row x).filter (fun z => decide (z ∈ row y))).length ≤ 1 := by
  unfold row; decide
theorem pal : ∀ a b c d : Hue, a ≠ b → a ≠ c → b ≠ c → d=a ∨ d=b ∨ d=c := by decide
theorem impossible (f : C → Hue) (h : ∀ x y, y ∈ row x → f x ≠ f y) : False := by
  have e0_1 := h 0 1 (by unfold row; decide)
  have e0_5 := h 0 5 (by unfold row; decide)
  have e0_6 := h 0 6 (by unfold row; decide)
  have e1_2 := h 1 2 (by unfold row; decide)
  have e1_6 := h 1 6 (by unfold row; decide)
  have e1_7 := h 1 7 (by unfold row; decide)
  have e2_3 := h 2 3 (by unfold row; decide)
  have e2_7 := h 2 7 (by unfold row; decide)
  have e2_8 := h 2 8 (by unfold row; decide)
  have e3_4 := h 3 4 (by unfold row; decide)
  have e3_8 := h 3 8 (by unfold row; decide)
  have e3_9 := h 3 9 (by unfold row; decide)
  have e4_5 := h 4 5 (by unfold row; decide)
  have e4_9 := h 4 9 (by unfold row; decide)
  have e5_10 := h 5 10 (by unfold row; decide)
  have e5_13 := h 5 13 (by unfold row; decide)
  have e6_11 := h 6 11 (by unfold row; decide)
  have e6_14 := h 6 14 (by unfold row; decide)
  have e7_10 := h 7 10 (by unfold row; decide)
  have e7_12 := h 7 12 (by unfold row; decide)
  have e8_11 := h 8 11 (by unfold row; decide)
  have e8_13 := h 8 13 (by unfold row; decide)
  have e9_12 := h 9 12 (by unfold row; decide)
  have e9_14 := h 9 14 (by unfold row; decide)
  have e10_12 := h 10 12 (by unfold row; decide)
  have e10_13 := h 10 13 (by unfold row; decide)
  have e11_13 := h 11 13 (by unfold row; decide)
  have e11_14 := h 11 14 (by unfold row; decide)
  have e12_14 := h 12 14 (by unfold row; decide)
  have a0 : f 0 = f 0 := rfl
  have a1 : f 1 = f 1 := rfl
  have a6 : f 6 = f 6 := rfl
  rcases pal _ _ _ (f 2) e0_1 e0_6 e1_6 with a2|a2|a2
  ·
    rcases pal _ _ _ (f 7) e0_1 e0_6 e1_6 with a7|a7|a7
    ·
      exact e2_7 (a2.trans a7.symm)
    ·
      exact e1_7 (a1.trans a7.symm)
    ·
      rcases pal _ _ _ (f 3) e0_1 e0_6 e1_6 with a3|a3|a3
      ·
        exact e2_3 (a2.trans a3.symm)
      ·
        rcases pal _ _ _ (f 8) e0_1 e0_6 e1_6 with a8|a8|a8
        ·
          exact e2_8 (a2.trans a8.symm)
        ·
          exact e3_8 (a3.trans a8.symm)
        ·
          rcases pal _ _ _ (f 4) e0_1 e0_6 e1_6 with a4|a4|a4
          ·
            rcases pal _ _ _ (f 9) e0_1 e0_6 e1_6 with a9|a9|a9
            ·
              exact e4_9 (a4.trans a9.symm)
            ·
              exact e3_9 (a3.trans a9.symm)
            ·
              rcases pal _ _ _ (f 5) e0_1 e0_6 e1_6 with a5|a5|a5
              ·
                exact e0_5 (a0.trans a5.symm)
              ·
                rcases pal _ _ _ (f 10) e0_1 e0_6 e1_6 with a10|a10|a10
                ·
                  rcases pal _ _ _ (f 13) e0_1 e0_6 e1_6 with a13|a13|a13
                  ·
                    exact e10_13 (a10.trans a13.symm)
                  ·
                    exact e5_13 (a5.trans a13.symm)
                  ·
                    exact e8_13 (a8.trans a13.symm)
                ·
                  exact e5_10 (a5.trans a10.symm)
                ·
                  exact e7_10 (a7.trans a10.symm)
              ·
                rcases pal _ _ _ (f 10) e0_1 e0_6 e1_6 with a10|a10|a10
                ·
                  rcases pal _ _ _ (f 12) e0_1 e0_6 e1_6 with a12|a12|a12
                  ·
                    exact e10_12 (a10.trans a12.symm)
                  ·
                    rcases pal _ _ _ (f 13) e0_1 e0_6 e1_6 with a13|a13|a13
                    ·
                      exact e10_13 (a10.trans a13.symm)
                    ·
                      rcases pal _ _ _ (f 11) e0_1 e0_6 e1_6 with a11|a11|a11
                      ·
                        rcases pal _ _ _ (f 14) e0_1 e0_6 e1_6 with a14|a14|a14
                        ·
                          exact e11_14 (a11.trans a14.symm)
                        ·
                          exact e12_14 (a12.trans a14.symm)
                        ·
                          exact e6_14 (a6.trans a14.symm)
                      ·
                        exact e11_13 (a11.trans a13.symm)
                      ·
                        exact e6_11 (a6.trans a11.symm)
                    ·
                      exact e5_13 (a5.trans a13.symm)
                  ·
                    exact e7_12 (a7.trans a12.symm)
                ·
                  rcases pal _ _ _ (f 12) e0_1 e0_6 e1_6 with a12|a12|a12
                  ·
                    rcases pal _ _ _ (f 13) e0_1 e0_6 e1_6 with a13|a13|a13
                    ·
                      rcases pal _ _ _ (f 11) e0_1 e0_6 e1_6 with a11|a11|a11
                      ·
                        exact e11_13 (a11.trans a13.symm)
                      ·
                        rcases pal _ _ _ (f 14) e0_1 e0_6 e1_6 with a14|a14|a14
                        ·
                          exact e12_14 (a12.trans a14.symm)
                        ·
                          exact e11_14 (a11.trans a14.symm)
                        ·
                          exact e6_14 (a6.trans a14.symm)
                      ·
                        exact e6_11 (a6.trans a11.symm)
                    ·
                      exact e10_13 (a10.trans a13.symm)
                    ·
                      exact e5_13 (a5.trans a13.symm)
                  ·
                    exact e10_12 (a10.trans a12.symm)
                  ·
                    exact e7_12 (a7.trans a12.symm)
                ·
                  exact e5_10 (a5.trans a10.symm)
          ·
            exact e3_4 (a3.trans a4.symm)
          ·
            rcases pal _ _ _ (f 5) e0_1 e0_6 e1_6 with a5|a5|a5
            ·
              exact e0_5 (a0.trans a5.symm)
            ·
              rcases pal _ _ _ (f 9) e0_1 e0_6 e1_6 with a9|a9|a9
              ·
                rcases pal _ _ _ (f 10) e0_1 e0_6 e1_6 with a10|a10|a10
                ·
                  rcases pal _ _ _ (f 13) e0_1 e0_6 e1_6 with a13|a13|a13
                  ·
                    exact e10_13 (a10.trans a13.symm)
                  ·
                    exact e5_13 (a5.trans a13.symm)
                  ·
                    exact e8_13 (a8.trans a13.symm)
                ·
                  exact e5_10 (a5.trans a10.symm)
                ·
                  exact e7_10 (a7.trans a10.symm)
              ·
                exact e3_9 (a3.trans a9.symm)
              ·
                exact e4_9 (a4.trans a9.symm)
            ·
              exact e4_5 (a4.trans a5.symm)
      ·
        rcases pal _ _ _ (f 8) e0_1 e0_6 e1_6 with a8|a8|a8
        ·
          exact e2_8 (a2.trans a8.symm)
        ·
          rcases pal _ _ _ (f 11) e0_1 e0_6 e1_6 with a11|a11|a11
          ·
            rcases pal _ _ _ (f 13) e0_1 e0_6 e1_6 with a13|a13|a13
            ·
              exact e11_13 (a11.trans a13.symm)
            ·
              exact e8_13 (a8.trans a13.symm)
            ·
              rcases pal _ _ _ (f 5) e0_1 e0_6 e1_6 with a5|a5|a5
              ·
                exact e0_5 (a0.trans a5.symm)
              ·
                rcases pal _ _ _ (f 4) e0_1 e0_6 e1_6 with a4|a4|a4
                ·
                  rcases pal _ _ _ (f 9) e0_1 e0_6 e1_6 with a9|a9|a9
                  ·
                    exact e4_9 (a4.trans a9.symm)
                  ·
                    rcases pal _ _ _ (f 14) e0_1 e0_6 e1_6 with a14|a14|a14
                    ·
                      exact e11_14 (a11.trans a14.symm)
                    ·
                      exact e9_14 (a9.trans a14.symm)
                    ·
                      exact e6_14 (a6.trans a14.symm)
                  ·
                    exact e3_9 (a3.trans a9.symm)
                ·
                  exact e4_5 (a4.trans a5.symm)
                ·
                  exact e3_4 (a3.trans a4.symm)
              ·
                exact e5_13 (a5.trans a13.symm)
          ·
            exact e8_11 (a8.trans a11.symm)
          ·
            exact e6_11 (a6.trans a11.symm)
        ·
          exact e3_8 (a3.trans a8.symm)
  ·
    exact e1_2 (a1.trans a2.symm)
  ·
    rcases pal _ _ _ (f 7) e0_1 e0_6 e1_6 with a7|a7|a7
    ·
      rcases pal _ _ _ (f 3) e0_1 e0_6 e1_6 with a3|a3|a3
      ·
        rcases pal _ _ _ (f 8) e0_1 e0_6 e1_6 with a8|a8|a8
        ·
          exact e3_8 (a3.trans a8.symm)
        ·
          rcases pal _ _ _ (f 11) e0_1 e0_6 e1_6 with a11|a11|a11
          ·
            rcases pal _ _ _ (f 13) e0_1 e0_6 e1_6 with a13|a13|a13
            ·
              exact e11_13 (a11.trans a13.symm)
            ·
              exact e8_13 (a8.trans a13.symm)
            ·
              rcases pal _ _ _ (f 5) e0_1 e0_6 e1_6 with a5|a5|a5
              ·
                exact e0_5 (a0.trans a5.symm)
              ·
                rcases pal _ _ _ (f 10) e0_1 e0_6 e1_6 with a10|a10|a10
                ·
                  exact e7_10 (a7.trans a10.symm)
                ·
                  exact e5_10 (a5.trans a10.symm)
                ·
                  exact e10_13 (a10.trans a13.symm)
              ·
                exact e5_13 (a5.trans a13.symm)
          ·
            exact e8_11 (a8.trans a11.symm)
          ·
            exact e6_11 (a6.trans a11.symm)
        ·
          exact e2_8 (a2.trans a8.symm)
      ·
        rcases pal _ _ _ (f 8) e0_1 e0_6 e1_6 with a8|a8|a8
        ·
          rcases pal _ _ _ (f 11) e0_1 e0_6 e1_6 with a11|a11|a11
          ·
            exact e8_11 (a8.trans a11.symm)
          ·
            rcases pal _ _ _ (f 13) e0_1 e0_6 e1_6 with a13|a13|a13
            ·
              exact e8_13 (a8.trans a13.symm)
            ·
              exact e11_13 (a11.trans a13.symm)
            ·
              rcases pal _ _ _ (f 5) e0_1 e0_6 e1_6 with a5|a5|a5
              ·
                exact e0_5 (a0.trans a5.symm)
              ·
                rcases pal _ _ _ (f 10) e0_1 e0_6 e1_6 with a10|a10|a10
                ·
                  exact e7_10 (a7.trans a10.symm)
                ·
                  exact e5_10 (a5.trans a10.symm)
                ·
                  exact e10_13 (a10.trans a13.symm)
              ·
                exact e5_13 (a5.trans a13.symm)
          ·
            exact e6_11 (a6.trans a11.symm)
        ·
          exact e3_8 (a3.trans a8.symm)
        ·
          exact e2_8 (a2.trans a8.symm)
      ·
        exact e2_3 (a2.trans a3.symm)
    ·
      exact e1_7 (a1.trans a7.symm)
    ·
      exact e2_7 (a2.trans a7.symm)
theorem spread (S : C → Prop) (h : S 0) (step : ∀ x y, y ∈ row x → S x → S y) (v : C) : S v := by
  have t0 := h
  have t1 := step 0 1 (by unfold row; decide) t0
  have t5 := step 0 5 (by unfold row; decide) t0
  have t6 := step 0 6 (by unfold row; decide) t0
  have t2 := step 1 2 (by unfold row; decide) t1
  have t7 := step 1 7 (by unfold row; decide) t1
  have t3 := step 2 3 (by unfold row; decide) t2
  have t8 := step 2 8 (by unfold row; decide) t2
  have t4 := step 3 4 (by unfold row; decide) t3
  have t9 := step 3 9 (by unfold row; decide) t3
  have t10 := step 5 10 (by unfold row; decide) t5
  have t13 := step 5 13 (by unfold row; decide) t5
  have t11 := step 6 11 (by unfold row; decide) t6
  have t14 := step 6 14 (by unfold row; decide) t6
  have t12 := step 7 12 (by unfold row; decide) t7
  have m : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 := by revert v; decide
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
end Hard
