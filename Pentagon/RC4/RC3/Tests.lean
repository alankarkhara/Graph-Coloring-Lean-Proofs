import Fast
namespace Tests
open Two
-- A five-cycle with two constraints on the same traversal.
def exampleGraph (k : Pos) : Data Pos Pos Bool :=
  ⟨id,next,fun _ => id,fun _ _ => false,fun t _ => if t then k else 0⟩
def idx : Var Pos Bool → Fin 9
  | .inl i => ⟨i.val,by omega⟩
  | .inr (.inl false) => 5
  | .inr (.inl true) => 6
  | .inr (.inr false) => 7
  | .inr (.inr true) => 8
def answer (k : Pos) := Fast.run (exampleGraph k) idx [false,true] positions
def positive : Bool :=
  match answer 0 with
  | none => false
  | some c =>
    let d := fun i => (c (next i)-c i)%3
    positions.all (fun i => c i ≥ 0 && c i < 3 && d i != 0 &&
      (d i == d 0) == (i == 0))
theorem feasible : positive = true := by native_decide
theorem conflict : (answer 1).isSome = false := by native_decide
def chainTest (b : Nat) :=
  let s := (Chain.build b b).state
  (Layout.edges b).all (fun e => s e.1.1 e.1.2 != s e.2.1 e.2.2)
theorem examples : [2,3,5,10].all chainTest = true := by native_decide
end Tests
