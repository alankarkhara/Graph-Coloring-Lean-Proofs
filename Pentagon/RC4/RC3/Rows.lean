import Words
namespace Census
open Chain Boundary
def accepts (r : Nat) (w : Word × Word) (c : Block) :=
  (r == 0 || joinW w.1 (first c)) && (r == 2 || joinW (lastW r c) w.2)
def tally (r : Nat) (cs : List Block) (w : Word × Word) :=
  let xs := cs.filter (accepts r w)
  (xs.length,(xs.bind (mark r)).eraseDups.length)
theorem tallyMap (r : Nat) (cs : List Block) (w : Word × Word) :
    let ls := (cs.map (data r)).filter fun d => r == 0 || joinW w.1 d.1
    let fs := ls.filter fun d => r == 2 || joinW d.2.1 w.2
    (fs.length,(fs.bind fun d => d.2.2).eraseDups.length) = tally r cs w := by
  have mapF {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
      (l.map f).filter p = (l.filter (fun a => p (f a))).map f := by
    induction l with
    | nil => rfl
    | cons a l ih => by_cases h : p (f a) <;> simp [h,ih]
  dsimp only
  rw [mapF,mapF,List.filter_filter,List.length_map,List.bind_map]
  unfold tally accepts
  have b (x y : Bool) : decide (y=true ∧ x=true) = (x && y) := by cases x <;> cases y <;> rfl
  simp only [data,b]
theorem everyContext (r : Nat) (hr : r ≤ 2) (cs : List Block) :
    row r cs = (contexts r).map (tally r cs) := by
  have eq : contexts r = pairs (if r == 0 then [[]] else normal)
      (if r == 2 then [[]] else if r == 0 then normal else ws) := by
    match r with
    | 0 | 1 | 2 => rfl
    | _+3 => omega
  rw [row,eq,pairs,List.map_bind]
  congr 1
  funext x
  rw [List.map_map]
  exact List.map_inj_left.mpr fun y _ => tallyMap r cs (x,y)
theorem extensions (m : Bool) (r : Nat) (w : Word × Word) :
    ((colors m).filter (accepts r w)).Nodup ∧
    ∀ t, t ∈ (colors m).filter (accepts r w) ↔ t ∈ colors m ∧ accepts r w t = true :=
  ⟨List.Pairwise.filter _ (noRepeats m).1,fun _ => List.mem_filter⟩
#print axioms everyContext
#print axioms extensions
end Census
