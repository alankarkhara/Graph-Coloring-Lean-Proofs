import CutSets
import Inventory
namespace Census
open Layout Chain Cut
def wins (a b c d e : Nat) :=
  if a<b ∧ a<c ∧ a<d ∧ a<e ∧ b<e then 1 else 0
def least (a b c d e : Nat) :=
  if a<b ∧ a<c ∧ a<d ∧ a<e then 1 else 0
theorem directions (a b c d e : Nat) (h : b ≠ e) :
    wins a b c d e + wins a e d c b = least a b c d e := by
  unfold wins least
  repeat' first | omega | split

set_option maxHeartbeats 2000000
theorem exactlyOne (a b c d e : Nat) (nd : [a,b,c,d,e].Nodup) :
    (wins a b c d e + wins a e d c b) +
    (wins b c d e a + wins b a e d c) +
    (wins c d e a b + wins c b a e d) +
    (wins d e a b c + wins d c b a e) +
    (wins e a b c d + wins e d c b a) = 1 := by
  simp [List.nodup_cons] at nd
  rw [directions a b c d e (by omega),directions b c d e a (by omega),
    directions c d e a b (by omega),directions d e a b c (by omega),
    directions e a b c d (by omega)]
  let z := min a (min b (min c (min d e)))
  have ha : z ≤ a := by dsimp only [z]; omega
  have hb : z ≤ b := by dsimp only [z]; omega
  have hc : z ≤ c := by dsimp only [z]; omega
  have hd : z ≤ d := by dsimp only [z]; omega
  have he : z ≤ e := by dsimp only [z]; omega
  have one : z=a ∨ z=b ∨ z=c ∨ z=d ∨ z=e := by dsimp only [z]; omega
  unfold least
  rcases one with h|h|h|h|h
  all_goals repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
  all_goals decide

def key (x : Vertex) := x.1*30+x.2
theorem keyInj (b : Nat) (x y : Vertex) (hx : valid b x) (hy : valid b y)
    (e : key x = key y) : x=y := by
  have small (z : Vertex) (hz : valid b z) : z.2<30 := by
    have h := hz.2
    unfold size at h; split at h <;> omega
  have l := small x hx
  have r := small y hy
  unfold key at e
  exact Prod.ext (by omega) (by omega)

local instance : LT (Nat × Nat) := ⟨fun x y => x.1*30+x.2 < y.1*30+y.2⟩
local instance : DecidableRel (fun a b : Nat × Nat => a < b) := fun a b => inferInstanceAs (Decidable (a.1*30+a.2 < b.1*30+b.2))
theorem fiveSpec (q : List Vertex) :
    q ∈ five ↔ ∃ a ∈ verts 5, ∃ b, adj 5 a b ∧ ∃ c, adj 5 b c ∧
      ∃ d, adj 5 c d ∧ ∃ e, adj 5 d e ∧
      (key a<key b ∧ key a<key c ∧ key a<key d ∧ key a<key e ∧ key b<key e ∧
        adj 5 a e ∧ [a,b,c,d,e].Nodup) ∧ q=[a,b,c,d,e] := by
  unfold five
  rw [canonical]
  simp only [step,exactEdges]
  <;> rfl
#print axioms exactlyOne
#print axioms fiveSpec
end Census
