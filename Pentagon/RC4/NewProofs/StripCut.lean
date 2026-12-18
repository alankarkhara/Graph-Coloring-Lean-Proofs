import RimCut
namespace Grid.Cut
open Node V
set_option maxHeartbeats 1800000
variable {t : Nat} {b : Node → Bool} {c : Edges} {v : Bool}
def targetRow (r a : Nat) := 3*r+a%3+a/3
def lane (r a : Nat) := 2*targetRow r a+1
def special (j : Nat) (e : Node × Node) := axis e=0 ∨ axis e=2*(2*j+1)+2
instance (j : Nat) (e : Node × Node) : Decidable (special j e) := by unfold special; infer_instance
theorem stripPay (h : Covers t b c) {i a : Nat} (hi : i<bc t) (ha : a<6)
    (inner : i<ic t) (ne : b (box i a) ≠ v)
    (w : b (base (.o (i/(2*t)) (targetRow (i%(2*t)) a)))=v) :
    ∃ e ∈ c, special (i/(2*t)) e ∧ ticket b v e=a := by
  by_cases u : b (base (site t i a))=v
  · obtain ⟨e,k,r,s⟩ := boxPay h hi ha ne u
    exact ⟨e,k,.inl r,s⟩
  have l := realSite t i a hi ha
  rw [site,if_pos inner] at l u
  let j := i/(2*t)
  let r := 3*(i%(2*t))+a%3
  let y := r+a/3
  change j<3*t+2 ∧ r<6*t at l
  have ly : live t (.o j y) := ⟨l.1,by omega⟩
  have step : edge (.s j r) (.o j y) := by simp [edge,y]; omega
  obtain ⟨e,k,q⟩ := charge h (x:=base (.s j r)) (y:=base (.o j y)) l ly step u w
  refine ⟨e,k,.inr ?_,?_⟩
  · unfold orient at q
    split at q
    · rw [q]; simp [axis,col,j]
    · have eq := congrArg reverseArc q
      change e=_ at eq
      rw [eq]; simp [axis,col,j,reverseArc]
  unfold ticket; rw [q]
  simp [portTag,y,r]; omega
theorem stripBounds {i a : Nat} (inner : i<ic t) (ha : a<6) :
    i/(2*t)<3*t+2 ∧ targetRow (i%(2*t)) a≤6*t := by
  unfold ic at inner
  have ht : 0<2*t := by by_cases e : t=0; simp [e] at inner; omega
  have k := Nat.mod_lt i ht
  exact ⟨(Nat.div_lt_iff_lt_mul ht).mpr inner,by unfold targetRow; omega⟩
theorem neighboring (h : Covers t b c) (small : c.length≤4) (com : Common t b c v)
    (unif : Uniform t b) {i : Nat} (hi : i<bc t) (inner : i<ic t) (ne : b (box i 0)≠v)
    (x y : Nat) (hx : x≤6*t+4) (hy : y≤6*t) (diff : x≠2*(i/(2*t))+1) :
    bit b y x=v := by
  apply Classical.byContradiction
  intro bad
  let j := i/(2*t)
  let r := i%(2*t)
  let pay := fun e => if special j e then lane r (ticket b v e) else axis e
  have rowPay (a : Nat) (ha : a<6) : lane r a ∈ c.map pay := by
    obtain ⟨u,p⟩ := stripBounds inner ha
    by_cases z : b (base (.o j (targetRow r a)))=v
    · obtain ⟨e,k,s,q⟩ := stripPay h hi ha inner (by rw [unif i hi a (by omega)]; exact ne) z
      exact List.mem_map.mpr ⟨e,k,by simp [pay,j,s,q]⟩
    have eq : hor (targetRow r a) (2*j+1)=.o j (targetRow r a) := by
      unfold hor; rw [if_neg (by omega),show (2*j+1)/2=j by omega]
    obtain ⟨e,k,s⟩ := List.mem_map.mp (com.rows (targetRow r a) (2*j+1) p (by omega)
      (by rw [bit,eq]; exact z))
    have q : ¬special j e := by unfold special; omega
    exact List.mem_map.mpr ⟨e,k,by rw [show pay e=axis e from if_neg q]; exact s⟩
  obtain ⟨e,k,s⟩ := List.mem_map.mp (com.cols y x hy hx bad)
  have q : ¬special j e := by unfold special; omega
  have last : 2*x+2 ∈ c.map pay := List.mem_map.mpr ⟨e,k,by rw [show pay e=axis e from if_neg q]; exact s⟩
  let L := [lane r 0,lane r 1,lane r 2,lane r 5,2*x+2]
  have nd : L.Nodup := by simp [L,lane,targetRow]; omega
  have sub : ∀ a ∈ L, a ∈ c.map pay := by
    intro a ha
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · exact rowPay 0 (by decide)
    · exact rowPay 1 (by decide)
    · exact rowPay 2 (by decide)
    · exact rowPay 5 (by decide)
    exact last
  have := subsetSize nd sub
  simp [L] at this; omega
def recover : Node × Node → Nat
| (base (.o j y), base (.e k _)) => if j=k then y%3 else 3+(y+2)%3
| _ => 7
theorem stripSame (h : Covers t b c) (small : c.length≤4) (com : Common t b c v)
    (unif : Uniform t b) {i : Nat} (hi : i<bc t) (inner : i<ic t) :
    b (box i 0)=v := by
  apply Classical.byContradiction
  intro ne
  let j := i/(2*t)
  let r := i%(2*t)
  let pay := fun e => if special j e then ticket b v e else recover (orient b (!v) e)
  have sub : ∀ a ∈ List.range 6, a ∈ c.map pay := by
    intro a ha
    have ka := List.mem_range.mp ha
    obtain ⟨u,p⟩ := stripBounds inner ka
    let y := targetRow r a
    by_cases z : b (base (.o j y))=v
    · obtain ⟨e,k,s,q⟩ := stripPay h hi ka inner (by rw [unif i hi a (by omega)]; exact ne) z
      exact List.mem_map.mpr ⟨e,k,by simp [pay,j,s,q]⟩
    let m := j+a/3
    have w := neighboring h small com unif hi inner ne (2*m) y (by omega) p (by omega)
    rw [bit,show hor y (2*m)=.e m y by simp [hor]] at w
    have adj : edge (.o j y) (.e m y) := by simp [edge,m]; omega
    obtain ⟨e,k,s⟩ := charge h (x:=base (.o j y)) (y:=base (.e m y)) ⟨u,p⟩ ⟨by omega,p⟩ adj z w
    have q : ¬special j e := by
      unfold orient at s
      split at s
      · rw [s]; simp [special,axis,col]; split <;> omega
      · have eq := congrArg reverseArc s
        change e=_ at eq
        rw [eq]; simp [special,axis,col,reverseArc]; split <;> omega
    apply List.mem_map.mpr
    refine ⟨e,k,?_⟩
    dsimp only [pay]
    rw [if_neg q,s]
    simp [recover,m,y,targetRow]; split <;> omega
  have := subsetSize (List.nodup_range 6) sub
  simp at this; omega
theorem uniformCut (ht : 0<t) (h : Covers t b c) (small : c.length≤4)
    (unif : Uniform t b) : ∃ w, (shore t b w).length≤1 := by
  obtain ⟨v,com,S,d,k,m⟩ := common ht h small
  refine ⟨!v,noFlip ht h small v ?_ S d k m⟩
  intro i hi a ha
  rw [unif i hi a ha]
  by_cases p : i<ic t
  · exact stripSame h small com unif hi p
  exact rimSame h small com unif hi p
#print axioms uniformCut
end Grid.Cut
