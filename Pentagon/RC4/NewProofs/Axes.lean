import NoFlip
namespace Grid.Cut
open V Node
set_option maxHeartbeats 2000000
def axis : Node × Node → Nat
| (base v,base w) => if col v = col w then 2*col v+2 else 2*row v+1
| _ => 0
variable {t : Nat} {b : Node → Bool} {c : Edges} {v : Bool}
theorem travel (h : Covers t b c) (p : Nat → V) (n a : Nat)
    (lv : ∀ j, j ≤ n → live t (p j))
    (step : ∀ j, j<n → edge (p j) (p (j+1)) ∧
      axis (base (p j),base (p (j+1)))=a ∧ axis (base (p (j+1)),base (p j))=a)
    (absent : a ∉ c.map axis) (j : Nat) (hj : j≤n) :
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

theorem rflat (h : Covers t b c) (r : Nat) (hr : r≤6*t) (a : 2*r+1 ∉ c.map axis)
    (x : Nat) (hx : x≤6*t+4) : bit b r x=bit b r 0 := by
  refine travel h (hor r) (6*t+4) _ ?_ ?_ a x hx
  · intro j hj; unfold hor; split <;> simp [live] <;> omega
  · intro j _; unfold hor; split <;> split <;> simp [axis,col,row,edge] <;>
      (repeat' split) <;> omega
theorem cflat (h : Covers t b c) (x : Nat) (hx : x≤6*t+4) (a : 2*x+2 ∉ c.map axis)
    (r : Nat) (hr : r≤6*t) : bit b r x=bit b 0 x := by
  have q := travel h (ver x) (len t x) _ (by
    intro j hj; unfold len at hj; unfold ver
    split
    · simp [live]; split at hj <;> omega
    split <;> simp [live] <;> split at hj <;> omega) (by
    intro j _; unfold ver
    split
    · simp [edge,axis,col]; omega
    split <;> split <;> simp [edge,axis,col] <;> omega) a
  by_cases e : x%2=0
  · simpa [bit,hor,ver,e] using q r (by simpa [len,e] using hr)
  · simpa [bit,hor,ver,e, Nat.mul_mod] using q (2*r) (by simp [len,e]; omega)
structure Common (t : Nat) (b : Node → Bool) (c : Edges) (v : Bool) : Prop where
  rows : ∀ r x, r≤6*t → x≤6*t+4 → bit b r x ≠ v → 2*r+1 ∈ c.map axis
  cols : ∀ r x, r≤6*t → x≤6*t+4 → bit b r x ≠ v → 2*x+2 ∈ c.map axis
theorem common (ht : 0<t) (h : Covers t b c) (small : c.length≤4) :
    ∃ v, Common t b c v ∧ ∃ S : List (Nat × Nat), S.Nodup ∧ S.length≤4 ∧
      ∀ r x, (r,x) ∈ S ↔ Exceptional t b v r x := by
  obtain ⟨v,S,d,k,m⟩ := few ht h small
  refine ⟨v,⟨?_,?_⟩,S,d,k,m⟩
  · intro r x hr hx ne
    apply Classical.byContradiction
    intro z
    have f := rflat h r hr z
    obtain ⟨j,hj,abs⟩ := missing (S.map Prod.snd) (by simpa using k) id (by simp)
    apply abs
    exact List.mem_map.mpr ⟨(r,j),(m r j).mpr ⟨hr,by omega,by rw [f j (by omega),← f x hx]; exact ne⟩,rfl⟩
  · intro r x hr hx ne
    apply Classical.byContradiction
    intro z
    have f := cflat h x hx z
    obtain ⟨i,hi,abs⟩ := missing (S.map Prod.fst) (by simpa using k) id (by simp)
    apply abs
    exact List.mem_map.mpr ⟨(i,x),(m i x).mpr ⟨by omega,hx,by rw [f i (by omega),← f r hr]; exact ne⟩,rfl⟩
def ticket (b : Node → Bool) (v : Bool) (e : Node × Node) := portTag (orient b (!v) e)
theorem charge (h : Covers t b c) {x y : Node} (hx : liveN t x) (hy : liveN t y)
    (e : WN t x y) (u : b x ≠ v) (w : b y=v) :
    ∃ z ∈ c, orient b (!v) z=(x,y) := by
  have a : b x = !v := by cases v <;> cases k : b x <;> simp_all
  rcases (h x y).mp ⟨⟨hx,hy,e⟩,by rw [w]; exact u⟩ with k|k
  · exact ⟨_,k,by simp [orient,a]⟩
  · exact ⟨_,k,by simp [orient,w,reverseArc]⟩
theorem boxPay (h : Covers t b c) {i a : Nat} (hi : i<bc t) (ha : a<6)
    (ne : b (box i a) ≠ v) (w : b (base (site t i a))=v) :
    ∃ z ∈ c, axis z=0 ∧ ticket b v z=a := by
  obtain ⟨z,k,q⟩ := charge h (x:=box i a) (y:=base (site t i a)) ⟨hi,by omega⟩
    (realSite t i a hi ha) ⟨hi,ha,rfl⟩ ne w
  refine ⟨z,k,?_,by unfold ticket; rw [q]; rfl⟩
  unfold orient at q
  split at q
  · rw [q]; rfl
  · have eq := congrArg reverseArc q
    change z=_ at eq
    rw [eq]; rfl
end Grid.Cut
