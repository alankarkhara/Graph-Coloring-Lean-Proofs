import Boundary
import Counting
open Boundary Pinning
namespace Chain
abbrev Word := List Nat
abbrev Block := Nat → Nat
abbrev State := Nat → Block
def ws := words 6
def first (c : Block) := (List.range 6).map c
def lastW (r : Nat) (c : Block) :=
  (List.range 6).map (fun j => c (if r == 1 then 6+j else j))
def joinW (x y : Word) := matchPaths (fun i => x[i]!) (fun i => y[i]!)
def good (r : Nat) (c : Block) : Bool :=
  ((List.range (if r == 1 then 30 else 24)).all (fun j => c j < 3)) &&
  ((if r == 1 then edges1 else edges0).all (fun (u,v) => c u != c v)) &&
  ws.contains (first c) && ws.contains (lastW r c)
def mark (r : Nat) (c : Block) : List Nat :=
  let q := if r == 0 then pent0 else if r == 1 then pent1 else pent2
  let ds := (q.zip (q.drop 1 ++ q.take 1)).map fun (u,v) => (c v + 3 - c u) % 3
  (indexed ds).filterMap fun (d,i) => if ds.count d == 1 then some i else none
def fits (r : Nat) (x y : Word) (c : Block) : Bool :=
  good r c && (r == 0 || joinW x (first c)) &&
  (r == 2 || joinW (lastW r c) y) && (mark r c).length == 1
def cert0 := data0.toUTF8
def cert1 := data1.toUTF8
def cert2 := data2.toUTF8
-- Undo the normalization of the first exterior word and recheck all colors.
def pick (r : Nat) (x y : Word) (a : Nat) : Block :=
  let w := if r == 0 then y else x
  let h := w[0]!
  let j := w[1]!
  let norm := fun z => if z == h then 0 else if z == j then 1 else 2
  let t := normal.indexOf (w.map norm)
  let u := if r == 1 then 96*t + ws.indexOf (y.map norm) else t
  let start := (3*u+a)*(if r == 1 then 30 else 24)
  let arr := if r == 0 then cert0 else if r == 1 then cert1 else cert2
  fun i => if i < (if r == 1 then 30 else 24) then
    let v := arr[start+i]!.toNat - 48
    if v == 0 then h else if v == 1 then j else 3-h-j
  else 0

def triple (r : Nat) (x y : Word) : Bool :=
  let f := pick r x y
  let m := fun a => mark r (f a)
  fits r x y (f 0) && fits r x y (f 1) && fits r x y (f 2) &&
  m 0 != m 1 && m 0 != m 2 && m 1 != m 2
theorem allContexts :
    [0,1,2].all (fun r => ws.all fun x => ws.all fun y => triple r x y) = true := by
  native_decide
theorem three (r : Nat) (x y : Word) (hr : r ≤ 2) (hx : x ∈ ws) (hy : y ∈ ws) :
    triple r x y = true := by
  have h : r ∈ [0,1,2] := by simp; omega
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp allContexts r h) x hx) y hy
end Chain
