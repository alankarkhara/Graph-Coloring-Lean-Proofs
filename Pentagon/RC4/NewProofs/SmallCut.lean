import EdgeCount
namespace Grid.Cut
open V Node
set_option maxHeartbeats 1500000
abbrev Edges := List (Node × Node)
def tag : Node × Node → Nat
| (base v,base w) => if col v = col w then 2*col v+1 else 2*row v
| _ => 0
def Covers (t : Nat) (b : Node → Bool) (c : Edges) :=
  ∀ x y, ((liveN t x ∧ liveN t y ∧ WN t x y) ∧ b x ≠ b y) ↔
    (x,y) ∈ c ∨ (y,x) ∈ c
variable {t : Nat} {b : Node → Bool} {c : Edges}
theorem along (h : Covers t b c) (p : Nat → V) (n a : Nat)
    (lv : ∀ j, j ≤ n → live t (p j))
    (step : ∀ j, j<n → edge (p j) (p (j+1)) ∧
      tag (base (p j),base (p (j+1)))=a ∧ tag (base (p (j+1)),base (p j))=a)
    (absent : a ∉ c.map tag) (j : Nat) (hj : j≤n) :
    b (base (p j))=b (base (p 0)) := by
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [← ih (by omega)]
    symm
    apply Classical.byContradiction
    intro ne
    obtain ⟨e,f,g⟩ := step i hj
    apply absent
    rcases (h (base (p i)) (base (p (i+1)))).mp ⟨⟨lv i (by omega),lv _ hj,e⟩,ne⟩ with u|u
    · exact List.mem_map.mpr ⟨_,u,f⟩
    · exact List.mem_map.mpr ⟨_,u,g⟩
def bit (b : Node → Bool) (r x : Nat) := b (base (hor r x))
theorem flatRow (h : Covers t b c) (r : Nat) (hr : r≤6*t) (a : 2*r ∉ c.map tag)
    (x : Nat) (hx : x≤6*t+4) : bit b r x=bit b r 0 := by
  refine along h (hor r) (6*t+4) _ ?_ ?_ a x hx
  · intro j hj; unfold hor; split <;> simp [live] <;> omega
  · intro j _; unfold hor; split <;> split <;> simp [tag,col,row,edge] <;>
      (repeat' split) <;> omega
theorem flatCol (h : Covers t b c) (x : Nat) (hx : x≤6*t+4) (a : 2*x+1 ∉ c.map tag)
    (r : Nat) (hr : r≤6*t) : bit b r x=bit b 0 x := by
  have q := along h (ver x) (len t x) _ (by
    intro j hj; unfold len at hj; unfold ver
    split
    · simp [live]; split at hj <;> omega
    split <;> simp [live] <;> split at hj <;> omega) (by
    intro j _; unfold ver
    split
    · simp [edge,tag,col]; omega
    split <;> split <;> simp [edge,tag,col] <;> omega) a
  by_cases e : x%2=0
  · simpa [bit,hor,ver,e] using q r (by simpa [len,e] using hr)
  · simpa [bit,hor,ver,e, Nat.mul_mod] using q (2*r) (by simp [len,e]; omega)
theorem subsetSize {α : Type} [DecidableEq α] {l m : List α} (nd : l.Nodup)
    (sub : ∀ x ∈ l, x ∈ m) : l.length ≤ m.length := by
  induction l generalizing m with
  | nil => simp
  | cons x xs ih =>
    have u := sub x (by simp)
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have z := ih (m:=m.erase x) d (by
      intro y hy
      have ne : y ≠ x := by intro e; subst y; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub y (by simp [hy])))
    rw [List.length_erase_of_mem u] at z
    have := List.length_pos_of_mem u
    simp; omega
theorem missing (l : List Nat) (h : l.length ≤ 4) (f : Nat → Nat)
    (inj : ∀ i j, f i=f j → i=j) : ∃ i, i≤4 ∧ f i ∉ l := by
  apply Classical.byContradiction
  intro bad
  have k := subsetSize (m:=l) (ndImage (List.range 5) f (List.nodup_range _) (fun i _ j _ => inj i j))
    (by
      intro x hx
      obtain ⟨i,m,rfl⟩ := List.mem_map.mp hx
      exact Classical.byContradiction (fun u => bad ⟨i,Nat.le_of_lt_succ (List.mem_range.mp m),u⟩))
  simp at k; omega
def lines (n : Nat) (f : Nat → Nat) (l : List Nat) :=
  (List.range (n+1)).filter (fun i => decide (f i ∈ l))
theorem budget (n m : Nat) (l : List Nat) :
    (lines n (fun r => 2*r) l).length + (lines m (fun x => 2*x+1) l).length ≤ l.length := by
  let R := lines n (fun r => 2*r) l
  let C := lines m (fun x => 2*x+1) l
  let L := R.map (fun r => 2*r) ++ C.map (fun x => 2*x+1)
  have nd : L.Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨ndImage _ _ ((List.nodup_range _).sublist (List.filter_sublist _)) ?_,
      ndImage _ _ ((List.nodup_range _).sublist (List.filter_sublist _)) ?_,?_⟩
    · intro i _ j _ e; dsimp at e; omega
    · intro i _ j _ e; dsimp at e; omega
    · intro a ha b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
      omega
  have q := subsetSize (m:=l) nd (by
    intro a ha
    rcases List.mem_append.mp ha with u|u <;>
      obtain ⟨i,v,rfl⟩ := List.mem_map.mp u <;>
      exact of_decide_eq_true (List.mem_filter.mp v).2)
  simpa only [L,List.length_append,List.length_map] using q
def rect (R C : List Nat) := R.bind (fun r => C.map (Prod.mk r))
theorem rectangle {R C : List Nat} (d : R.Nodup) (e : C.Nodup) :
    (rect R C).Nodup ∧ (rect R C).length=R.length*C.length ∧
    ∀ i j, (i,j) ∈ rect R C ↔ i ∈ R ∧ j ∈ C := by
  induction R with
  | nil => simp [rect]
  | cons r l ih =>
    obtain ⟨n,k⟩ := List.nodup_cons.mp d
    obtain ⟨u,v,w⟩ := ih k
    change (C.map (Prod.mk r) ++ rect l C).Nodup ∧ _ 
    refine ⟨List.pairwise_append.mpr ⟨ndImage _ _ e (by intro a _ b _ h; exact congrArg Prod.snd h),u,?_⟩,?_,?_⟩
    · intro x hx y hy q
      obtain ⟨a,_,f⟩ := List.mem_map.mp hx
      rw [← q,← f] at hy
      exact n ((w r a).mp hy).1
    · change (C.map (Prod.mk r) ++ rect l C).length=_
      simp [v,Nat.succ_mul,Nat.add_comm]
    · intro i j
      change (i,j) ∈ C.map (Prod.mk r) ++ rect l C ↔ _
      simp only [List.mem_append,List.mem_map,Prod.mk.injEq,w,List.mem_cons]
      by_cases h : i=r
      · subst i; simp [n]
      simp [h,Ne.symm h]
theorem productBound (r x : Nat) (h : r+x≤4) : r*x≤4 := by
  have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  rcases this with z|z|z|z|z <;> rw [z] <;> omega
def Exceptional (t : Nat) (b : Node → Bool) (v : Bool) (r x : Nat) :=
  r≤6*t ∧ x≤6*t+4 ∧ bit b r x ≠ v
theorem few (ht : 0<t) (h : Covers t b c) (small : c.length ≤ 4) :
    ∃ v : Bool, ∃ S : List (Nat × Nat), S.Nodup ∧ S.length ≤ 4 ∧
      ∀ r x, (r,x) ∈ S ↔ Exceptional t b v r x := by
  let l := c.map tag
  have hl : l.length≤4 := by simpa [l] using small
  obtain ⟨i,hi,ai⟩ := missing l hl (fun r => 2*r) (by intro a d e; dsimp at e; omega)
  obtain ⟨j,hj,aj⟩ := missing l hl (fun x => 2*x+1) (by intro a d e; dsimp at e; omega)
  let v := bit b i j
  let R := lines (6*t) (fun r => 2*r) l
  let C := lines (6*t+4) (fun x => 2*x+1) l
  have d : R.Nodup := (List.nodup_range _).sublist (List.filter_sublist _)
  have e : C.Nodup := (List.nodup_range _).sublist (List.filter_sublist _)
  obtain ⟨nd,k,m⟩ := rectangle d e
  have size := productBound R.length C.length (Nat.le_trans (budget _ _ l) hl)
  let p := fun z : Nat × Nat => bit b z.1 z.2 != v
  refine ⟨v,(rect R C).filter p,nd.sublist (List.filter_sublist _),
    Nat.le_trans (List.length_filter_le _ _) (by rw [k]; exact size),?_⟩
  intro r x
  rw [List.mem_filter,m]
  simp only [List.mem_filter,m,R,C,lines,List.mem_range,decide_eq_true_eq,p,bne_iff_ne,Exceptional]
  constructor
  · rintro ⟨⟨⟨a,_⟩,⟨d',_⟩⟩,z⟩; exact ⟨by omega,by omega,z⟩
  rintro ⟨hr,hx,z⟩
  have ri := flatRow h i (by omega) ai
  have cj := flatCol h j (by omega) aj
  refine ⟨⟨⟨by omega,?_⟩,⟨by omega,?_⟩⟩,z⟩
  · apply Classical.byContradiction
    intro a
    have rr := flatRow h r hr a
    apply z
    change bit b r x = bit b i j
    rw [rr x hx,← rr j (by omega),cj r hr,cj i (by omega)]
  · apply Classical.byContradiction
    intro a
    have cc := flatCol h x hx a
    apply z
    change bit b r x = bit b i j
    rw [cc r hr,← cc i (by omega),ri x hx,ri j (by omega)]
#print axioms few
end Grid.Cut
