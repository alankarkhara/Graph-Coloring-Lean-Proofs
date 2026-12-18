import WidthMin
namespace Grid
set_option maxHeartbeats 3000000
abbrev Table := List (List Nat × Array Nat)
def colorTable : Table :=
  ((Wide.words 6).zip Wide.picks).map (fun z => (z.1,Wide.pool (z.2.headD 0)))
def fetch (key : List Nat) : Table → Array Nat × Nat
| [] => (#[],0)
| (k,a)::l => if key=k then (a,1) else
    let z := fetch key l
    (z.1,z.2+1)
theorem lookupCost (key : List Nat) (l : Table) : (fetch key l).2≤l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    obtain ⟨k,c⟩ := a
    rw [fetch]; split <;> simp <;> omega
theorem tableChecked : colorTable.length=729 ∧ (Wide.words 6).all
    (fun w => Wide.ok w (fetch w colorTable).1)=true := by native_decide
def readBlock (t i : Nat) := fetch (exterior (layout t) basePaint i) colorTable
def labelState (t : Nat) : State := ⟨basePaint,fun i => (readBlock t i).1⟩
theorem genericGood (t : Nat) (tab : Table) (ok : (Wide.words 6).all (fun w => Wide.ok w (fetch w tab).1)=true) :
    good (layout t) ⟨basePaint,fun i => (fetch (exterior (layout t) basePaint i) tab).1⟩ := by
  refine ⟨baseProper t,?_⟩
  intro i _
  have h := Wide.covers (exterior (layout t) basePaint i) (by
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact Fin.isLt _)
  rw [show (exterior (layout t) basePaint i).length=6 by simp [exterior]] at h
  exact List.all_eq_true.mp ok (exterior (layout t) basePaint i) h
theorem labelGood (t : Nat) : good (layout t) (labelState t) := genericGood t colorTable tableChecked.2
def blockWork (t i : Nat) := 6+(readBlock t i).2+24
def labelWork (t : Nat) := (vertices t).length+totalBy (blockWork t) (List.range (bc t))
theorem labelColoring (t : Nat) :
    painted t (labelState t) ∧ fixedSize t (labelState t) ∧
    labelWork t ≤ 33*(vertices t).length := by
  obtain ⟨h,m⟩ := iffColor.mp (labelGood t)
  refine ⟨h,m,?_⟩
  have sum (l : List Nat) : totalBy (blockWork t) l≤759*l.length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons i l ih =>
      have c := lookupCost (exterior (layout t) basePaint i) colorTable
      rw [tableChecked.1] at c
      change (readBlock t i).2≤729 at c
      change 6+(readBlock t i).2+24+totalBy (blockWork t) l ≤ 759*l.length.succ
      omega
  have k := sum (List.range (bc t))
  rw [List.length_range] at k
  have n : 24*bc t≤(vertices t).length := by rw [order]; unfold count; omega
  unfold labelWork; omega
#print axioms labelColoring
end Grid
