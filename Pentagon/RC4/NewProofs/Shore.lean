import Forest
namespace Grid.Cut
variable {t : Nat}
noncomputable def incidences (t : Nat) (l : List Node) : List Node → Nat
| [] => 0
| x::xs => degreeIn t x l + incidences t l xs
theorem addTarget (g : Geometry t) (a : Node) (l s : List Node) :
    incidences t (a::l) s = degreeIn t a s + incidences t l s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [incidences,degreeIn,ih,degreeIn,incidences,rev g x a]; omega
theorem twice (g : Geometry t) (l : List Node) (lv : ∀ x ∈ l, liveN t x) :
    incidences t l l = 2*inside t l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have z : link t a a=0 := by
      unfold link; split
      · exact False.elim (g.simple a (lv a (by simp)) (by assumption))
      rfl
    rw [incidences,degreeIn,z,addTarget g,ih (fun x h => lv x (by simp [h])),inside]; omega
def fromX (a : Node) (c : Edges) := c.filter (fun z => z.1 == a)
def allocation (c : Edges) : List Node → Nat
| [] => 0
| a::s => (fromX a c).length + allocation c s
theorem insert (e : Node × Node) (c : Edges) (s : List Node) (nd : s.Nodup) :
    allocation (e::c) s = allocation c s + (if e.1 ∈ s then 1 else 0) := by
  induction s with
  | nil => simp [allocation]
  | cons a s ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    rw [allocation,allocation,ih d]
    by_cases k : e.1=a
    · simp [fromX,k,n,List.filter_cons]; omega
    · simp [fromX,List.filter_cons,k]; omega
theorem capacity (c : Edges) (s : List Node) (d : s.Nodup) :
    allocation c s ≤ c.length := by
  induction c with
  | nil =>
    clear d
    induction s with
    | nil => exact Nat.le_refl _
    | cons a s ih => simpa [allocation,fromX] using ih
  | cons e c ih => rw [insert e c s d,List.length_cons]; split <;> omega
noncomputable def neighbors (t : Nat) (a : Node) (s : List Node) :=
  s.filter (fun x => decide (link t a x = 1))
theorem nlen (t : Nat) (a : Node) (s : List Node) :
    (neighbors t a s).length = degreeIn t a s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have := one t a x
    unfold neighbors at *
    rw [List.filter_cons,degreeIn]
    split <;> simp_all <;> omega
def orient (b : Node → Bool) (v : Bool) (e : Node × Node) :=
  if b e.1=v then e else reverseArc e
theorem localBound (g : Geometry t) {b : Node → Bool} {c : Edges} (h : Covers t b c)
    (v : Bool) (s : List Node) (mem : ∀ x, x ∈ s ↔ liveN t x ∧ b x=v)
    (a : Node) (ha : a ∈ s) :
    4 ≤ degreeIn t a s + (fromX a (c.map (orient b v))).length := by
  obtain ⟨u,w⟩ := (mem a).mp ha
  obtain ⟨l,d,k,m⟩ := g.regular a u
  let f := fromX a (c.map (orient b v))
  have sub : ∀ x ∈ l, x ∈ neighbors t a s ++ f.map Prod.snd := by
    intro x hx
    obtain ⟨p,q⟩ := (m x).mp hx
    apply List.mem_append.mpr
    by_cases e : b x=v
    · left
      have z : link t a x=1 := by
        unfold link; split
        · rfl
        · contradiction
      exact List.mem_filter.mpr ⟨(mem x).mpr ⟨p,e⟩,by simp [z]⟩
    right
    have y : (a,x) ∈ c.map (orient b v) := by
      rcases (h a x).mp ⟨⟨u,p,q⟩,by simp [w,Ne.symm e]⟩ with j|j
      · exact List.mem_map.mpr ⟨_,j,by simp [orient,w]⟩
      · exact List.mem_map.mpr ⟨_,j,by simp [orient,e,reverseArc]⟩
    exact List.mem_map.mpr ⟨(a,x),List.mem_filter.mpr ⟨y,by simp⟩,rfl⟩
  simpa only [k,List.length_append,nlen,List.length_map,f] using subsetSize d sub
theorem boundary (g : Geometry t) {b : Node → Bool} {c : Edges} (h : Covers t b c)
    (v : Bool) (s : List Node) (nd : s.Nodup) (mem : ∀ x, x ∈ s ↔ liveN t x ∧ b x=v) :
    4*s.length ≤ 2*inside t s + c.length := by
  let f := c.map (orient b v)
  have sum (l : List Node) (sub : ∀ x ∈ l, x ∈ s) :
      4*l.length ≤ incidences t s l + allocation f l := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      have k := ih (fun y hy => sub y (by simp [hy]))
      have q : 4 ≤ degreeIn t x s + (fromX x f).length :=
        localBound g h v s mem x (sub x (by simp))
      rw [List.length_cons,incidences,allocation]; omega
  have z := sum s (fun _ u => u)
  rw [twice g s (fun x hx => ((mem x).mp hx).1)] at z
  have m : allocation f s ≤ c.length := by simpa only [f,List.length_map] using capacity f s nd
  omega
def shore (t : Nat) (b : Node → Bool) (v : Bool) :=
  (vertices t).filter (fun x => b x == v)
theorem shoreBound (ht : 0<t) {b : Node → Bool} {c : Edges} (h : Covers t b c)
    (v : Bool) (pos : 0 < (shore t b v).length) (low : (shore t b v).length≤4) :
    2*(shore t b v).length + 2 ≤ c.length := by
  have g := geometry t ht
  have d : (shore t b v).Nodup := g.nodup.sublist (List.filter_sublist _)
  have m : ∀ x, x ∈ shore t b v ↔ liveN t x ∧ b x=v := by simp [shore,g.complete]
  have u := boundary g h v _ d m
  have k := forest g _ d (fun x hx => ((m x).mp hx).1) low
  omega
theorem excludeSmall (ht : 0<t) {b : Node → Bool} {c : Edges} (h : Covers t b c)
    (small : c.length≤4) (v : Bool) :
    (shore t b v).length=0 ∨ ((shore t b v).length=1 ∧ c.length=4) ∨
    5≤(shore t b v).length := by
  have := shoreBound ht h v
  omega
#print axioms excludeSmall
end Grid.Cut
