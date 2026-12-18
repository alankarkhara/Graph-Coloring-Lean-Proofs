import Targets
namespace Grid
set_option maxHeartbeats 2000000
inductive V where
| e (i r : Nat)
| o (i r : Nat)
| s (i r : Nat)
deriving DecidableEq
open V
def live (t : Nat) : V → Prop
| e i r => i≤3*t+2 ∧ r≤6*t
| o i r => i<3*t+2 ∧ r≤6*t
| s i r => i<3*t+2 ∧ r<6*t
def edge : V → V → Prop
| e i r, e j u => i=j ∧ (r+1=u ∨ u+1=r)
| e i r, o j u | o j u, e i r => (i=j ∨ i=j+1) ∧ r=u
| o i r, s j u | s j u, o i r => i=j ∧ (r=u ∨ r=u+1)
| _,_ => False
def paint (f : Paint) : V → C
| e i r => f.even i r
| o i r => f.odd i r
| s i r => f.sub i r
theorem edges {t : Nat} {f : Paint} (h : Proper t f) (a b : V)
    (ha : live t a) (hb : live t b) (ab : edge a b) : paint f a ≠ paint f b := by
  cases a <;> cases b <;> simp [live,edge,paint] at *
  · rename_i i r j u
    obtain ⟨rfl,z⟩ := ab
    rcases z with rfl|rfl
    · exact h.vert _ _ ha.1 (by omega)
    · exact Ne.symm (h.vert _ _ ha.1 (by omega))
  · obtain ⟨z,rfl⟩ := ab
    rcases z with rfl|rfl
    · exact Ne.symm (h.horiz _ _ hb.1 hb.2).1
    · exact Ne.symm (h.horiz _ _ hb.1 hb.2).2
  · obtain ⟨z,rfl⟩ := ab
    rcases z with rfl|rfl
    · exact (h.horiz _ _ ha.1 ha.2).1
    · exact (h.horiz _ _ ha.1 ha.2).2
  · obtain ⟨rfl,z⟩ := ab
    rcases z with rfl|rfl
    · exact Ne.symm (h.split _ _ hb.1 hb.2).1
    · exact Ne.symm (h.split _ _ hb.1 hb.2).2
  · obtain ⟨rfl,z⟩ := ab
    rcases z with rfl|rfl
    · exact (h.split _ _ ha.1 ha.2).1
    · exact (h.split _ _ ha.1 ha.2).2
def verts (q : Face) : List V :=
  let i := q.col
  let r := q.row
  let j := if q.right then i+1 else i
  [e j r,o i r,s i r,o i (r+1),e j (r+1)]
def original : V → Prop | s _ _ => False | _ => True
def bit : V → Nat | e _ r => r%2 | o _ r => (r+1)%2 | s _ _ => 0
theorem flip (a b : V) (ha : original a) (hb : original b) (h : edge a b) :
    bit a + bit b = 1 := by
  cases a <;> cases b <;> simp [original,edge,bit] at * <;> omega
def faceOf (a b c d z : V) := ∃ q : Face, ∀ v, v ∈ [a,b,c,d,z] ↔ v ∈ verts q
theorem faceOf.rot {a b c d z : V} (h : faceOf b c d z a) : faceOf a b c d z := by
  obtain ⟨q,k⟩ := h
  refine ⟨q,fun v => ?_⟩
  rw [←k]
  simp [or_comm,or_left_comm,or_assoc]
theorem anchored {i r : Nat} {a b d z : V}
    (ab : edge a b) (bc : edge b (s i r)) (cd : edge (s i r) d)
    (de : edge d z) (ea : edge z a) (ne : b≠d) : faceOf a b (s i r) d z := by
  cases b <;> cases d <;> simp [edge] at bc cd
  obtain ⟨rfl,k⟩ := bc
  obtain ⟨rfl,m⟩ := cd
  cases a <;> cases z <;> simp [edge] at ab de ea
  obtain ⟨u,rfl⟩ := ab
  obtain ⟨v,rfl⟩ := de
  obtain ⟨rfl,_⟩ := ea
  rcases u with h|h
  · subst_vars
    rename_i u1 col u2 h1
    refine ⟨⟨col,r,false⟩,?_⟩
    rcases k with l|l <;> rcases m with n|n <;> subst_vars <;> simp_all [verts,or_comm,or_left_comm,or_assoc]
  · subst_vars
    rename_i u1 col u2 h1
    refine ⟨⟨u1,r,true⟩,?_⟩
    rcases k with l|l <;> rcases m with n|n <;> subst_vars <;> simp_all [verts,or_comm,or_left_comm,or_assoc]
theorem oddFace {a b c d z : V} (ab : edge a b) (bc : edge b c)
    (cd : edge c d) (de : edge d z) (ea : edge z a)
    (nd : [a,b,c,d,z].Nodup) : faceOf a b c d z := by
  have aux {u v w x y : V} (h : ¬original w) (a : edge u v) (b : edge v w) (c : edge w x)
      (d : edge x y) (e : edge y u) (n : v≠x) : faceOf u v w x y := by
    cases w <;> simp [original] at h
    exact anchored a b c d e n
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  by_cases hc : original c
  case neg => exact aux hc ab bc cd de ea nd.2.1.2.1
  by_cases hd : original d
  case neg => exact (aux hd bc cd de ea ab nd.2.2.1.2).rot
  by_cases hz : original z
  case neg => exact (aux hz cd de ea ab bc (Ne.symm nd.1.2.2.1)).rot.rot
  by_cases ha : original a
  case neg => exact (aux ha de ea ab bc cd (Ne.symm nd.2.1.2.2)).rot.rot.rot
  by_cases hb : original b
  case neg => exact (aux hb ea ab bc cd de nd.1.2.1).rot.rot.rot.rot
  have := flip a b ha hb ab
  have := flip b c hb hc bc
  have := flip c d hc hd cd
  have := flip d z hd hz de
  have := flip z a hz ha ea
  omega
structure Ring where
  a : V
  b : V
  c : V
  d : V
  z : V
  ab : edge a b
  bc : edge b c
  cd : edge c d
  dz : edge d z
  za : edge z a
  nd : [a,b,c,d,z].Nodup
def Ring.seq (q : Ring) := [q.a,q.b,q.c,q.d,q.z]
theorem Ring.unit (q : Ring) : ∃ j, ∀ v, v ∈ q.seq ↔ v ∈ verts j :=
  oddFace q.ab q.bc q.cd q.dz q.za q.nd
noncomputable def Ring.face (q : Ring) := Classical.choose q.unit
theorem viewMap (f : Paint) (q : Face) : view f q = (verts q).map (paint f) := rfl
theorem transfer (f u : Paint) (pins : List Ring) (h : keeps f u (pins.map Ring.face)) :
    ∀ q ∈ pins, q.seq.map (paint u) = q.seq.map (paint f) := by
  intro q hq
  have k := h q.face (List.mem_map.mpr ⟨q,hq,rfl⟩)
  rw [viewMap,viewMap] at k
  exact List.map_congr_left fun v hv =>
    List.map_inj_left.mp k v ((Classical.choose_spec q.unit v).mp hv)
theorem arbitraryPins {t : Nat} (ht : t>0) (pins : List Ring) (f : Paint) (hf : Proper t f) :
    ∃ l : List Nat, l.Nodup ∧ t*t ≤ l.length + pins.length ∧
    (∀ z ∈ l, (target t z).col < 3*t+2 ∧ (target t z).row < 6*t) ∧
    ∀ a : Nat → Nat, (∀ z ∈ l, a z<5) →
      ∃ u, Proper t u ∧ (∀ q ∈ pins, q.seq.map (paint u)=q.seq.map (paint f)) ∧
      ∀ z ∈ l, mark (view u (target t z))=a z := by
  obtain ⟨l,n,b,h,k⟩ := core ht (pins.map Ring.face) f hf
  rw [List.length_map] at b
  refine ⟨l,n,b,h,?_⟩
  intro a ha
  obtain ⟨u,m,r,s⟩ := k a ha
  exact ⟨u,m,transfer _ _ _ r,s⟩
#print axioms arbitraryPins
end Grid
