import Sharp
import EdgeList
import Contexts
namespace Census
open Cut Chain Boundary
abbrev Check := List Nat → Block → Bool
def put (c : Block) (i a : Nat) : Block := fun j => if j = i then a else c j
def walk (k : Nat) (p : Check) : List Nat → Block → List Block
  | [], c => if p [] c then [c] else []
  | i::is, c => if p (i::is) c then
      (List.range k).bind fun a => walk k p is (put c i a)
    else []
def proper (m : Bool) (todo : List Nat) (c : Block) :=
  (fixed todo (links m)).all fun e => c e.1 != c e.2
def shore (c : Block) : Side := fun i => c i == 1
def small (m : Bool) (todo : List Nat) (c : Block) :=
  (todo.contains 0 || c 0 == 0) && decide (count (shore c) (fixed todo (links m)) ≤ 4)
def colors (m : Bool) := walk 3 (proper m) (order m) (fun _ => 0)
def cuts (m : Bool) := walk 2 (small m) (order m) (fun _ => 0)
def cutN (m : Bool) (k : Nat) := ((cuts m).filter fun c =>
  count (shore c) (links m) == k).length
def data (r : Nat) (c : Block) := (first c, lastW r c, mark r c)
def row (r : Nat) (cs : List Block) :=
  let ds := cs.map (data r)
  let left := if r == 0 then [[]] else normal
  let right := if r == 2 then [[]] else if r == 0 then normal else ws
  left.bind fun x =>
    let ls := ds.filter fun d => r == 0 || joinW x d.1
    right.map fun y =>
      let fs := ls.filter fun d => r == 2 || joinW d.2.1 y
      (fs.length, (fs.bind fun d => d.2.2).eraseDups.length)
def summaryRow (r : Nat) (cs : List Block) :=
  let xs := row r cs
  [xs.length, xs.foldl (fun n x => min n x.1) (cs.length+1),
   xs.foldl (fun n x => min n x.2) 6]
def nbr {α : Type} [DecidableEq α] (es : List (α × α)) (x : α) :=
  es.filterMap fun (u,v) => if x=u then some v else if x=v then some u else none
def cycles {α : Type} [DecidableEq α] [LT α] [DecidableRel (fun a b : α => a < b)]
    (vs : List α) (es : List (α × α)) :=
  vs.bind fun a => (nbr es a).bind fun b => (nbr es b).bind fun c =>
    (nbr es c).bind fun d => (nbr es d).bind fun e =>
    if a<b ∧ a<c ∧ a<d ∧ a<e ∧ b<e ∧ e ∈ nbr es a ∧ [a,b,c,d,e].Nodup
    then [[a,b,c,d,e]] else []
def localCycles (m : Bool) := cycles (List.range (size m)) (links m)
def verts (b : Nat) := (List.range b).bind fun i =>
  (List.range (size (mid b i))).map fun j => (i,j)
local instance : LT (Nat × Nat) := ⟨fun x y => x.1*30+x.2 < y.1*30+y.2⟩
local instance : DecidableRel (fun a b : Nat × Nat => a < b) := fun a b => inferInstanceAs (Decidable (a.1*30+a.2 < b.1*30+b.2))
def five := cycles (verts 5) (Layout.edges 5)
def internal (m : Bool) :=
  [size m, (links m).length, (localCycles m).length,
   (links m).length+1-size m, cutN m 3, cutN m 4]
def exampleRows := (List.range 4).map fun k => [k,5-2*k,3^(5-2*k)]
def report : List (List Nat) :=
  let e := colors false
  let m := colors true
  [internal false, internal true, summaryRow 0 e, summaryRow 1 m, summaryRow 2 e,
   [e.length,m.length,ws.length,normal.length,ws.length*2+ws.length^2],
   [(verts 5).length,(Layout.edges 5).length,five.length,30*5-11]] ++ exampleRows
end Census
