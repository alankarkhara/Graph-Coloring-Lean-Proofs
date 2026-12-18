import Wide
namespace Red
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
abbrev L := List Nat
abbrev Mask := Nat → Bool
def labels := List.range 24
def near (i j : Nat) := Wide.edges.contains (i,j) || Wide.edges.contains (j,i)
def table : Array L := #[[1, 6, 10], [0, 2, 11], [1, 3, 8], [2, 4, 17], [3, 5, 20], [4, 21, 23], [0, 9, 16, 19], [13, 15, 19, 23], [2, 12, 15, 21], [6, 14, 15, 20], [0, 13, 14, 18], [1, 15, 18, 22], [8, 16, 20, 23], [7, 10, 16, 21], [9, 10, 22, 23], [7, 8, 9, 11], [6, 12, 13, 22], [3, 19, 21, 22], [10, 11, 19, 20], [6, 7, 17, 18], [4, 9, 12, 18], [5, 8, 13, 17], [11, 14, 16, 17], [5, 7, 12, 14]]
def adj (i : Nat) := table[i]!
theorem exactAdj : labels.all (fun i => adj i == labels.filter (near i)) = true := by native_decide
def port (i : Nat) := 4-(adj i).length
def tot (f : Nat → Nat) : L → Nat
| [] => 0
| i::l => f i + tot f l
def hits (s : Mask) (i : Nat) := ((adj i).filter s).length
def val (s : Mask) (i : Nat) := if s i then port i else hits s i
def charge (s : Mask) := tot (val s) labels
def small (s : Mask) := (labels.filter s).length ≤ 2 ∨ (labels.filter s).length = 24
instance (s : Mask) : Decidable (small s) := by unfold small; infer_instance
def bound (s : Mask) (todo : L) := tot (fun i => if todo.contains i then 0 else
    if s i then port i else hits (fun j => !(todo.contains j) && s j) i) labels
def check (s : Mask) : L → Bool
| [] => decide (charge s > 6 ∨ small s)
| i::is => decide (bound s (i::is)>6) ||
   (check (fun j => if j=i then true else s j) is &&
    check (fun j => if j=i then false else s j) is)
theorem exhaustive : check (fun _ => false) labels = true := by native_decide
theorem data : tot port labels = 6 ∧ labels.Nodup ∧ labels.length=24 ∧
    labels.all (fun i => (adj i).length ≥ 3 && (adj i).length ≤ 4 &&
      (adj i).Nodup && !(near i i) && (decide (i<6) || (adj i).length == 4)) = true := by native_decide
theorem totalMono {l : L} {f g : Nat → Nat} (h : ∀ i ∈ l, f i ≤ g i) : tot f l ≤ tot g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
theorem filtMono {l : L} {s t : Mask} (h : ∀ i ∈ l, s i → t i) :
    (l.filter s).length ≤ (l.filter t).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have k := ih fun i hi => h i (by simp [hi])
    have m := h a (by simp)
    cases ha : s a <;> cases hb : t a <;> simp [ha,hb] at m ⊢ <;> omega
theorem adjMem {i j : Nat} (hi : i ∈ labels) (h : j ∈ adj i) : j ∈ labels := by
  rw [eq_of_beq (List.all_eq_true.mp exactAdj i hi)] at h
  exact (List.mem_filter.mp h).1
theorem pruning (s t : Mask) (todo : L) (h : ∀ j ∈ labels, j ∉ todo → s j=t j) :
    bound s todo ≤ charge t := by
  apply totalMono
  intro i hi
  by_cases hi' : i ∈ todo
  · simp [hi']
  simp [hi',h i hi hi',val]
  split
  · exact Nat.le_refl _
  apply filtMono
  intro j hj
  simp
  intro hn
  rw [h j (adjMem hi hj) hn]
  simp
theorem sound (s t : Mask) (todo : L) (h : ∀ j ∈ labels, j ∉ todo → s j=t j)
    (ok : check s todo = true) (low : charge t ≤ 6) : small t := by
  induction todo generalizing s with
  | nil =>
    have eq : labels.filter s = labels.filter t := List.filter_congr (fun i hi => h i hi (by simp))
    have b := pruning s t [] h
    simp [bound] at b
    change charge s ≤ _ at b
    simp only [check,decide_eq_true_eq,small,eq] at ok
    exact ok.resolve_left (by omega)
  | cons i is ih =>
    have b := pruning s t (i::is) h
    simp only [check,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    have sub : check (fun j => if j=i then t i else s j) is = true := by
      cases t i
      · exact (ok.resolve_left (by omega)).2
      · exact (ok.resolve_left (by omega)).1
    apply ih _ _ sub
    intro j hj hn
    by_cases e : j=i
    · simp [e]
    · simp [e,h j hj (by simp [e,hn])]
theorem census (t : Mask) (low : charge t ≤ 6) : small t :=
  sound _ t labels (fun _ hj hn => False.elim (hn hj)) exhaustive low
#print axioms census
end Red
