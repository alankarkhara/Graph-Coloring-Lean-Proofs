import Cuts
namespace Rank
open Cut Chain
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
