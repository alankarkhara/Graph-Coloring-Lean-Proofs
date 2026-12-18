import Cuts

namespace Rank
open Cut
abbrev Weight := Nat → Nat → Int
abbrev Potential := Nat → Int
def Fits (w : Weight) (p : Potential) (u v : Nat) :=
  (w u v - (p v - p u)) % 3 = 0
def Anti (w : Weight) := ∀ u v, w v u = - w u v
def Loop5 (w : Weight) (a b c d e : Nat) :=
  (w a b + w b c + w c d + w d e + w e a) % 3 = 0
def Internal (m : Bool) (i j : Nat) :=
  (i,j) ∈ links m ∨ (j,i) ∈ links m
def Closed (m : Bool) (w : Weight) := ∀ a b c d e,
  Internal m a b → Internal m b c → Internal m c d → Internal m d e → Internal m e a →
  [a,b,c,d,e].Nodup → Loop5 w a b c d e
theorem backward {w : Weight} {p : Potential} {a b : Nat}
    (ha : Anti w) (h : Fits w p a b) : Fits w p b a := by
  unfold Fits at *
  rw [ha a b]
  omega
theorem treeStep {w : Weight} {p : Potential} {a b : Nat}
    (h : p b = p a + w a b) : Fits w p a b := by unfold Fits; omega
theorem fifth {w : Weight} {p : Potential} {a b c d e : Nat}
    (h : Loop5 w a b c d e) (x : Fits w p a b) (y : Fits w p b c)
    (z : Fits w p c d) (t : Fits w p d e) : Fits w p e a := by
  unfold Loop5 at h
  unfold Fits at *
  omega

def allEdges (w : Weight) (p : Potential) : List Edge → Prop
 | [] => True
 | (a,b)::es => Fits w p a b ∧ allEdges w p es

theorem useEdges {w : Weight} {p : Potential} {es : List Edge}
    (h : allEdges w p es) (a b : Nat) (he : (a,b) ∈ es) : Fits w p a b := by
  induction es with
  | nil => simp at he
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    rcases List.mem_cons.mp he with h'|h'
    · cases h'; exact h.1
    · exact ih h.2 h'
end Rank
namespace Rank
open Cut
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem integrate_false (w : Weight) (ha : Anti w) (h : Closed false w) :
    ∃ p : Potential, allEdges w p (links false) := by
  let x0 : Int := 0
  let x1 := x0 + w 0 1
  let x10 := x0 + w 0 10
  let x2 := x1 + w 1 2
  let x11 := x1 + w 1 11
  let x18 := x10 + w 10 18
  let x3 := x2 + w 2 3
  let x22 := x11 + w 11 22
  let x20 := x18 + w 18 20
  let x17 := x3 + w 3 17
  let x16 := x22 + w 22 16
  let x4 := x20 + w 20 4
  let x9 := x20 + w 20 9
  let x19 := x17 + w 17 19
  let x6 := x9 + w 9 6
  let x14 := x9 + w 9 14
  let x15 := x9 + w 9 15
  let x7 := x15 + w 15 7
  let x23 := x7 + w 7 23
  let x5 := x23 + w 23 5
  let x12 := x23 + w 23 12
  let x8 := x12 + w 12 8
  let x21 := x8 + w 8 21
  let x13 := x21 + w 21 13
  let p : Potential := fun i => match i with
    | 0 => x0
    | 1 => x1
    | 2 => x2
    | 3 => x3
    | 4 => x4
    | 5 => x5
    | 6 => x6
    | 7 => x7
    | 8 => x8
    | 9 => x9
    | 10 => x10
    | 11 => x11
    | 12 => x12
    | 13 => x13
    | 14 => x14
    | 15 => x15
    | 16 => x16
    | 17 => x17
    | 18 => x18
    | 19 => x19
    | 20 => x20
    | 21 => x21
    | 22 => x22
    | 23 => x23
    | _ => 0
  have t1 : Fits w p 0 1 := treeStep rfl
  have t10 : Fits w p 0 10 := treeStep rfl
  have t2 : Fits w p 1 2 := treeStep rfl
  have t11 : Fits w p 1 11 := treeStep rfl
  have t18 : Fits w p 10 18 := treeStep rfl
  have t3 : Fits w p 2 3 := treeStep rfl
  have t22 : Fits w p 11 22 := treeStep rfl
  have t20 : Fits w p 18 20 := treeStep rfl
  have t17 : Fits w p 3 17 := treeStep rfl
  have t16 : Fits w p 22 16 := treeStep rfl
  have t4 : Fits w p 20 4 := treeStep rfl
  have t9 : Fits w p 20 9 := treeStep rfl
  have t19 : Fits w p 17 19 := treeStep rfl
  have t6 : Fits w p 9 6 := treeStep rfl
  have t14 : Fits w p 9 14 := treeStep rfl
  have t15 : Fits w p 9 15 := treeStep rfl
  have t7 : Fits w p 15 7 := treeStep rfl
  have t23 : Fits w p 7 23 := treeStep rfl
  have t5 : Fits w p 23 5 := treeStep rfl
  have t12 : Fits w p 23 12 := treeStep rfl
  have t8 : Fits w p 12 8 := treeStep rfl
  have t21 : Fits w p 8 21 := treeStep rfl
  have t13 : Fits w p 21 13 := treeStep rfl
  have z0 : Fits w p 11 18 := fifth
    (h 18 10 0 1 11 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    (backward ha t18) (backward ha t10) t1 t11
  have z1 : Fits w p 5 21 := fifth
    (h 21 8 12 23 5 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    (backward ha t21) (backward ha t8) (backward ha t12) t5
  have z2 : Fits w p 13 7 := fifth
    (h 7 23 5 21 13 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    t23 t5 z1 t13
  have z3 : Fits w p 8 15 := fifth
    (h 15 7 13 21 8 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    t7 (backward ha z2) (backward ha t13) (backward ha t21)
  have z4 : Fits w p 14 23 := fifth
    (h 23 7 15 9 14 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    (backward ha t23) (backward ha t7) (backward ha t15) t14
  have z5 : Fits w p 12 20 := fifth
    (h 20 9 15 8 12 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    t9 t15 (backward ha z3) (backward ha t8)
  have z6 : Fits w p 14 10 := fifth
    (h 10 18 20 9 14 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    t18 t20 t9 t14
  have z7 : Fits w p 15 11 := fifth
    (h 11 18 20 9 15 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    z0 t20 t9 t15
  have z8 : Fits w p 14 22 := fifth
    (h 22 11 18 10 14 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    (backward ha t22) z0 (backward ha t18) (backward ha z6)
  have z9 : Fits w p 12 16 := fifth
    (h 16 22 14 23 12 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    (backward ha t16) (backward ha z8) z4 t12
  have z10 : Fits w p 0 6 := fifth
    (h 6 9 14 10 0 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    (backward ha t6) t14 z6 (backward ha t10)
  have z11 : Fits w p 2 8 := fifth
    (h 8 15 11 1 2 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    z3 z7 (backward ha t11) t2
  have z12 : Fits w p 17 21 := fifth
    (h 21 8 2 3 17 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    (backward ha t21) (backward ha z11) t3 t17
  have z13 : Fits w p 4 5 := fifth
    (h 5 23 12 20 4 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    (backward ha t5) t12 z5 t4
  have z14 : Fits w p 16 6 := fifth
    (h 6 9 14 22 16 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    (backward ha t6) t14 z8 t16
  have z15 : Fits w p 13 10 := fifth
    (h 10 14 23 7 13 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    (backward ha z6) z4 (backward ha t23) (backward ha z2)
  have z16 : Fits w p 13 16 := fifth
    (h 16 12 23 7 13 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    (backward ha z9) (backward ha t12) (backward ha t23) (backward ha z2)
  have z17 : Fits w p 19 7 := fifth
    (h 7 13 21 17 19 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    (backward ha z2) (backward ha t13) (backward ha z12) t19
  have z18 : Fits w p 18 19 := fifth
    (h 19 7 15 11 18 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    z17 (backward ha t7) z7 z0
  have z19 : Fits w p 17 22 := fifth
    (h 22 11 18 19 17 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    (backward ha t22) z0 z18 (backward ha t19)
  have z20 : Fits w p 6 19 := fifth
    (h 19 18 10 0 6 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    (backward ha z18) (backward ha t18) (backward ha t10) z10
  have z21 : Fits w p 3 4 := fifth
    (h 4 5 21 17 3 (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by unfold Internal; simp [links,Wide.edges]) (by decide))
    z13 z1 (backward ha z12) (backward ha t17)
  exact ⟨p, t1, z10, t10, t2, t11, t3, z11, z21, t17, z13, (backward ha t4), z1, (backward ha t5), (backward ha t6), (backward ha z14), z20, (backward ha z2), (backward ha t7), (backward ha z17), t23, (backward ha t8), z3, t21, t14, t15, (backward ha t9), (backward ha z15), (backward ha z6), t18, (backward ha z7), z0, t22, z9, z5, (backward ha t12), z16, (backward ha t13), z8, z4, (backward ha t16), t19, z12, z19, z18, t20, True.intro⟩
end Rank
