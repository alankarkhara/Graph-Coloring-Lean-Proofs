import AllCuts
namespace Grid
open Node
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
abbrev LiveRing (t : Nat) := {p : Pentagon (layout t) // ∀ x ∈ trace (layout t) p, liveN t x}
def fullMarks (t : Nat) (s : State) (p : LiveRing t) := readMark t p.val s
def decode (l : List Nat) := (l.headD 0 + 3)%5
theorem positionCode :
    ∀ a b c d e : Fin 3, a≠b → b≠c → c≠d → d≠e → e≠a →
    decode (position [a.val,b.val,c.val,d.val,e.val]) = mark [a,b,c,d,e] := by native_decide
def faceRing (t i r : Nat) (hi : i<3*t+2) (hr : r<6*t) : LiveRing t :=
  ⟨⟨base (.e i r),base (.o i r),base (.s i r),base (.o i (r+1)),base (.e i (r+1)),
    by simp [loop5,wire,edge],by simp⟩,by
    intro x hx
    simp [trace] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp [liveN,live] <;> omega⟩
theorem faceDecode {t : Nat} (i r : Nat) (hi : i<3*t+2) (hr : r<6*t)
    {s : State} (hs : good (layout t) s) :
    decode (fullMarks t s (faceRing t i r hi hr)) = mark (view s.core ⟨i,r,false⟩) := by
  exact positionCode (s.core.even i r) (s.core.odd i r) (s.core.sub i r)
    (s.core.odd i (r+1)) (s.core.even i (r+1))
    (Ne.symm (hs.1.horiz i r hi (by omega)).1) (Ne.symm (hs.1.split i r hi hr).1)
    (hs.1.split i r hi hr).2 (hs.1.horiz i (r+1) hi hr).1 (Ne.symm (hs.1.vert i r (by omega) hr))
def okRing : List Nat → Bool
| [a,b,c,d,e] => decide (a<24 ∧ b<24 ∧ c<24 ∧ d<24 ∧ e<24 ∧
    _root_.Cut.Internal false a b ∧ _root_.Cut.Internal false b c ∧
    _root_.Cut.Internal false c d ∧ _root_.Cut.Internal false d e ∧
    _root_.Cut.Internal false e a ∧ [a,b,c,d,e].Nodup)
| _ => false
theorem ringsOK : Wide.qs.all okRing=true := by native_decide
theorem blockRead {t i : Nat} (hi : i<bc t) (q : List Nat) (hq : q ∈ Wide.qs) :
    ∃ p : LiveRing t, (∀ s, fullMarks t s p=Wide.mark (s.blocks i) q) ∧
    trace (layout t) p.val=q.map (box i) := by
  have k := List.all_eq_true.mp ringsOK q hq
  match q with
  | [a,b,c,d,e] =>
    simp only [okRing,decide_eq_true_eq] at k
    obtain ⟨A,B,C,D,E,f,g,h,j,l,n⟩ := k
    let p : Pentagon (layout t) := ⟨box i a,box i b,box i c,box i d,box i e,
      ⟨⟨rfl,f⟩,⟨rfl,g⟩,⟨rfl,h⟩,⟨rfl,j⟩,⟨rfl,l⟩,by simpa using n⟩,by
        intro x y m
        simp at m
        rcases m with u|u|u|u|u <;> exact u.1.symm ▸ hi⟩
    have liveP : ∀ x ∈ trace (layout t) p, liveN t x := by
      intro x m
      simp [p,trace] at m
      rcases m with rfl|rfl|rfl|rfl|rfl <;> exact ⟨hi,by assumption⟩
    exact ⟨⟨p,liveP⟩,fun _ => rfl,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp [okRing] at k
theorem projectionEq {t : Nat} (ht : 0<t) (l r : List Nat)
    (hl : ∀ i ∈ l, i<t*t) (hr : ∀ i ∈ r, i<bc t)
    {s u : State} (hs : good (layout t) s) (hu : good (layout t) u)
    (eq : fullMarks t s=fullMarks t u) : projection t l r s=projection t l r u := by
  unfold projection
  apply Prod.ext
  · apply List.map_congr_left
    intro z hz
    obtain ⟨a,b⟩ := valid t z ht (hl z hz)
    have p := faceDecode _ _ a b hs
    rw [eq,faceDecode _ _ a b hu] at p
    exact p.symm
  · apply List.map_congr_left
    intro i hi
    unfold Five.signature
    apply List.map_congr_left
    intro q hq
    obtain ⟨p,k,_⟩ := blockRead (hr i hi) q hq
    rw [← k s,← k u,eq]
theorem transferND {α β γ : Type} (l : List α) (f : α → β) (g : α → γ)
    (nd : (l.map f).Nodup)
    (h : ∀ x ∈ l, ∀ y ∈ l, g x=g y → f x=f y) : (l.map g).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at nd ⊢
    refine ⟨?_,ih nd.2 (fun x u y v => h x (by simp [u]) y (by simp [v]))⟩
    intro m
    obtain ⟨x,u,e⟩ := List.mem_map.mp m
    exact nd.1 (List.mem_map.mpr ⟨x,u,h x (by simp [u]) a (by simp) e⟩)
theorem fullMultiplicity {t : Nat} (ht : 0<t) (pins : List (Pentagon (layout t)))
    (s : State) (hs : good (layout t) s) :
    ∃ us : List State, (∀ u ∈ us, painted t u ∧ fixedSize t u ∧ agreesOn t pins s u) ∧
      (us.map (fullMarks t)).Nodup ∧ 5^(t*t-pins.length+(bc t-pins.length)) ≤ us.length := by
  obtain ⟨l,r,us,k,n,z,a,b⟩ := manySignatures ht pins s hs
  refine ⟨us,?_,transferND us _ _ n ?_,z⟩
  · intro u hu
    obtain ⟨p,q⟩ := iffColor.mp (k u hu).1
    refine ⟨p,q,?_⟩
    intro x hx
    unfold readMark
    rw [(k u hu).2 x hx]
  intro x hx y hy
  exact projectionEq ht l r a b (k x hx).1 (k y hy).1
#print axioms fullMultiplicity
end Grid
