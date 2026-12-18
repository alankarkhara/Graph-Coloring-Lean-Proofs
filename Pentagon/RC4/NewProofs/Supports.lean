import Inventory7
namespace Grid
open Node
set_option maxHeartbeats 2400000
variable {t : Nat}
abbrev Pins (t : Nat) := List (Pentagon (layout t))
def possible (pins : Pins t) (s : State) (p : LiveRing t) (k : Nat) :=
  ∃ u, painted t u ∧ fixedSize t u ∧ agreesOn t pins s u ∧ fullMarks t u p=[k]
noncomputable def support (pins : Pins t) (s : State) (p : LiveRing t) :=
  (List.range 5).filter (fun k => @decide (possible pins s p k) (Classical.propDecidable _))
noncomputable def cap (pins : Pins t) (s : State) (p : LiveRing t) := (support pins s p).length
theorem supports (pins : Pins t) (s : State) (p : LiveRing t) (L : List Nat)
    (d : L.Nodup) (h : ∀ k ∈ L, k<5 ∧ ∃ u, good (layout t) u ∧ keepsPins pins s u ∧ fullMarks t u p=[k]) :
    L.length ≤ cap pins s p := by
  apply Cut.subsetSize d
  intro k hk
  obtain ⟨a,u,g,b,c⟩ := h k hk
  obtain ⟨m,n⟩ := iffColor.mp g
  apply List.mem_filter.mpr
  letI : Decidable (possible pins s p k) := Classical.propDecidable _
  refine ⟨List.mem_range.mpr a,decide_eq_true ?_⟩
  refine ⟨u,m,n,?_,c⟩
  intro x hx
  unfold readMark
  rw [b x hx]
theorem ringNodes {p q : LiveRing t} (h : SameRing p q) (x : Node) :
    x ∈ nodes p ↔ x ∈ nodes q := by
  induction h with
  | refl => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | basic k p q e =>
    rw [e]
    cases k <;> simp [nodes,trace,step5,rot5,rev5,or_comm,or_left_comm,or_assoc]
def totalBy {α : Type} (f : α → Nat) (l : List α) := l.foldr (fun a n => f a+n) 0
theorem plusBy {α : Type} (f : α → Nat) (l r : List α) :
    totalBy f (l++r)=totalBy f l+totalBy f r := by
  induction l with
  | nil => simp [totalBy]
  | cons a l ih => change f a+totalBy f (l++r)=f a+totalBy f l+_; rw [ih,Nat.add_assoc]
def WideList (f : LiveRing t → Nat) (l : List (LiveRing t)) :=
  DistinctList l ∧ ∀ p ∈ l, 3≤f p
def delta (f : LiveRing t → Nat) := totalBy (fun p => f p-2)
def wideCount (f : LiveRing t → Nat) := totalBy (fun p => if 3≤f p then 1 else 0)
theorem onWide {f : LiveRing t → Nat} {l : List (LiveRing t)} (h : WideList f l) :
    wideCount f l=l.length ∧ delta f l+2*l.length=totalBy f l := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨u,v⟩ := ih ⟨(List.pairwise_cons.mp h.1).2,fun p hp => h.2 p (by simp [hp])⟩
    have k := h.2 a (by simp)
    change (if 3≤f a then 1 else 0)+wideCount f l=_ ∧ f a-2+delta f l+_=f a+totalBy f l
    rw [if_pos k,List.length_cons]; omega
theorem distinctQs : Wide.qs.Nodup := by decide
theorem distinguish : Wide.qs.all (fun q => Wide.qs.all (fun r =>
    !(q.all (fun a => r.contains a)) || q==r))=true := by native_decide
def boxTrace (i : Nat) (q : List Nat) (p : LiveRing t) := nodes p=q.map (box i)
theorem sameBox {p u : LiveRing t} {i j : Nat} {q r : List Nat} (a : q ∈ Wide.qs) (d : r ∈ Wide.qs)
    (e : boxTrace i q p) (g : boxTrace j r u) (h : SameRing p u) : i=j ∧ q=r := by
  unfold boxTrace at e g
  have k (x : Nat) (hx : x ∈ q) : i=j ∧ x ∈ r := by
    have z := (ringNodes h (box i x)).mp (by rw [e]; exact List.mem_map.mpr ⟨_,hx,rfl⟩)
    rw [g] at z
    obtain ⟨y,m,f⟩ := List.mem_map.mp z
    cases f; exact ⟨rfl,m⟩
  have l : (q.all (fun x => r.contains x))=true :=
    List.all_eq_true.mpr (fun x hx => by simpa using (k x hx).2)
  have z := List.all_eq_true.mp (List.all_eq_true.mp distinguish _ a) _ d
  rw [l] at z; simp at z
  refine ⟨?_,z⟩
  cases q with
  | nil => simp [Wide.qs] at a
  | cons x xs => exact (k x (by simp)).1
def InBox (i : Nat) (p : LiveRing t) := ∃ q ∈ Wide.qs, boxTrace i q p
theorem oneBox (pins : Pins t) (s : State) (i : Nat) (hi : i<bc t)
    (h : wideAt (layout t) pins s i) :
    ∃ l : List (LiveRing t), WideList (cap pins s) l ∧ l.length=11 ∧
      16≤delta (cap pins s) l ∧ ∀ p ∈ l, InBox i p := by
  obtain ⟨P,w,z⟩ := h
  have build (qs : List (List Nat)) (nd : qs.Nodup) (sub : ∀ q ∈ qs, q ∈ Wide.qs) :
      ∃ l : List (LiveRing t), WideList (cap pins s) l ∧ l.length=qs.length ∧
      qs.foldr (fun q n => (P q).length+n) 0 ≤ totalBy (cap pins s) l ∧
      ∀ p ∈ l, ∃ q ∈ qs, boxTrace i q p := by
    induction qs with
    | nil => exact ⟨[],by simp [WideList,DistinctList,totalBy]⟩
    | cons q qs ih =>
      obtain ⟨n,d⟩ := List.nodup_cons.mp nd
      have rest := fun y hy => sub y (List.mem_cons_of_mem _ hy)
      obtain ⟨l,wl,len,sm,keep⟩ := ih d rest
      have m := sub q (by simp)
      obtain ⟨p,read,eq⟩ := blockRead hi q m
      obtain ⟨a,b,c⟩ := w q m
      have price := supports pins s p (P q) a (by
        intro k hk
        obtain ⟨u,r,f,g,j⟩ := c k hk
        exact ⟨u,r,f,g,by rw [read,j]⟩)
      refine ⟨p::l,⟨List.pairwise_cons.mpr ⟨?_,wl.1⟩,?_⟩,by simp [len],?_,?_⟩
      · intro r hr e
        obtain ⟨y,v,k⟩ := keep r hr
        have same := (sameBox m (rest y v) (show boxTrace i q p from eq) k e).2
        exact n (same.symm ▸ v)
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|u
        · omega
        exact wl.2 r u
      · exact Nat.add_le_add price sm
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|u
        · exact ⟨q,by simp,eq⟩
        obtain ⟨y,v,k⟩ := keep r u
        exact ⟨y,by simp [v],k⟩
  obtain ⟨l,a,b,c,d⟩ := build Wide.qs distinctQs (fun _ u => u)
  have m := (onWide a).2
  have k : l.length=11 := b
  have := Nat.le_trans z c
  exact ⟨l,a,k,by omega,d⟩
theorem combine {f : LiveRing t → Nat} {l r : List (LiveRing t)} (a : WideList f l)
    (b : WideList f r) (h : ∀ p ∈ l, ∀ q ∈ r, ¬SameRing p q) : WideList f (l++r) := by
  refine ⟨List.pairwise_append.mpr ⟨a.1,b.1,h⟩,fun p m => ?_⟩
  exact (List.mem_append.mp m).elim (a.2 p) (b.2 p)
theorem blocksWide (pins : Pins t) (s : State) (hs : good (layout t) s) :
    ∃ l : List (LiveRing t), WideList (cap pins s) l ∧ 11*(bc t-pins.length)≤l.length ∧
      16*(bc t-pins.length)≤delta (cap pins s) l ∧ ∀ p ∈ l, ∃ i, InBox i p := by
  obtain ⟨r,d,k,m⟩ := manyBlocks t pins s hs
  have build (xs : List Nat) (nd : xs.Nodup) (sub : ∀ i ∈ xs, i ∈ r) :
      ∃ l : List (LiveRing t), WideList (cap pins s) l ∧ 11*xs.length=l.length ∧
      16*xs.length≤delta (cap pins s) l ∧ ∀ p ∈ l, ∃ i ∈ xs, InBox i p := by
    induction xs with
    | nil => exact ⟨[],by simp [WideList,DistinctList,delta,totalBy]⟩
    | cons i xs ih =>
      obtain ⟨n,a⟩ := List.nodup_cons.mp nd
      obtain ⟨l,u,f,g,y⟩ := ih a (fun j hj => sub j (by simp [hj]))
      obtain ⟨hi,w⟩ := m i (sub i (by simp))
      obtain ⟨b,v,e,h,q⟩ := oneBox pins s i hi w
      refine ⟨b++l,combine v u ?_,by rw [List.length_append,List.length_cons]; omega,?_,?_⟩
      · intro p hp z hz eq
        obtain ⟨j,hj,r1,r2,r3⟩ := y z hz
        obtain ⟨q1,q2,q3⟩ := q p hp
        exact n ((sameBox q2 r2 q3 r3 eq).1.symm ▸ hj)
      · unfold delta at *
        rw [plusBy,List.length_cons]; omega
      · intro p hp
        rcases List.mem_append.mp hp with j|j
        · exact ⟨i,by simp,q p j⟩
        obtain ⟨a1,a2,a3⟩ := y p j
        exact ⟨a1,by simp [a2],a3⟩
  obtain ⟨l,u,f,g,y⟩ := build r d (fun _ h => h)
  refine ⟨l,u,by omega,by omega,?_⟩
  intro p hp
  obtain ⟨i,_,e⟩ := y p hp
  exact ⟨i,e⟩
#print axioms blocksWide
end Grid
