import Normal
import Verified9
namespace Red
open Grid Grid.V Grid.Node
set_option maxHeartbeats 2500000
structure Encoding (t : Nat) (g : Graph) (S : L) where
  enc : Node → Nat
  dec : Nat → Node
  covers : ∀ a, liveN t a → enc a ∈ S
  into : ∀ x ∈ S, liveN t (dec x)
  fromTo : ∀ a, liveN t a → dec (enc a)=a
  toFrom : ∀ x ∈ S, enc (dec x)=x
  rows : ∀ x ∈ S, ∀ y ∈ S, y ∈ g.nb x ↔ wire (layout t) (dec x) (dec y)
variable {t : Nat} {g : Graph} {S : L} (e : Encoding t g S)
def vertsAt (i : Nat) := labels.map (fun j => e.enc (box i j))
theorem labelMem (i : Nat) (hi : i<bc t) (j : Nat) (hj : j ∈ labels) :
    liveN t (box i j) := ⟨hi,List.mem_range.mp hj⟩
theorem member (i : Nat) (hi : i<bc t) (x : Nat) :
    x ∈ vertsAt e i ↔ x ∈ S ∧ ∃ j, e.dec x = box i j := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have a := labelMem i hi j hj
    exact ⟨e.covers _ a,j,e.fromTo _ a⟩
  · rintro ⟨hx,j,k⟩
    have h := e.into x hx
    rw [k] at h
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr h.2,by rw [←k,e.toFrom x hx]⟩
theorem ndMap (f : Nat → Nat) (l : L) (h : l.Nodup)
    (inj : ∀ i ∈ l, ∀ j ∈ l, f i=f j → i=j) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨n,k⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih k (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj]))⟩
    intro m
    obtain ⟨j,hj,u⟩ := List.mem_map.mp m
    exact n ((inj j (by simp [hj]) a (by simp) u) ▸ hj)
theorem actualBlock (i : Nat) (hi : i<bc t) : Nonempty (Block g (vertsAt e i)) := by
  let f := fun j => e.enc (box i j)
  have back (j) (hj : j ∈ labels) : e.dec (f j)=box i j := e.fromTo _ (labelMem _ hi j hj)
  have inj (a : Nat) (ha : a ∈ labels) (b : Nat) (hb : b ∈ labels) (z : f a=f b) : a=b := by
    have k := congrArg e.dec z
    rw [back a ha,back b hb] at k
    exact (Node.box.inj k).2
  have inS (j) (hj : j ∈ labels) : f j ∈ S := e.covers _ (labelMem _ hi j hj)
  refine ⟨⟨f,rfl,ndMap f labels data.2.1 inj,?_⟩⟩
  intro j hj
  have m := List.all_eq_true.mp data.2.2.2 j hj
  simp only [Bool.and_eq_true,decide_eq_true_eq] at m
  refine same (ndI (g.nd _) _) (ndMap f _ m.1.1.2 (fun a ha b hb =>
    inj a (adjMem hj ha) b (adjMem hj hb))) ?_
  have row (k) (hk : k ∈ labels) : f k ∈ g.nb (f j) ↔ k ∈ adj j := by
    rw [e.rows _ (inS j hj) _ (inS k hk),back j hj,back k hk,
      eq_of_beq (List.all_eq_true.mp exactAdj j hj)]
    simp [wire,near,hk,List.contains_iff_exists_mem_beq]
  intro x
  constructor
  · intro h
    obtain ⟨a,b⟩ := memI.mp h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp b
    exact List.mem_map.mpr ⟨k,(row k hk).mp a,rfl⟩
  · intro h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have l := adjMem hj hk
    exact memI.mpr ⟨(row k l).mpr hk,List.mem_map.mpr ⟨k,l,rfl⟩⟩
def Remains (U : L) (n : Nat) :=
  ∀ x, x ∈ U ↔ x ∈ S ∧ (∀ i j, e.dec x=box i j → i<n)
theorem deleteBoxes (n : Nat) (hn : n≤bc t) (U : L) (h : Remains e U n) :
    ∃ T, Path g U T ∧ Remains e T 0 := by
  induction n generalizing U with
  | zero => exact ⟨U,.refl _,h⟩
  | succ n ih =>
    obtain ⟨a⟩ := actualBlock e n hn
    have sub : vertsAt e n ⊆ U := by
      intro x hx
      obtain ⟨hs,j,k⟩ := (member e n hn x).mp hx
      apply (h x).mpr
      refine ⟨hs,?_⟩
      intro i r eq
      rw [k] at eq
      have := (Node.box.inj eq).1
      omega
    have rest : Remains e (diff U (vertsAt e n)) n := by
      intro x
      rw [memD,h,member e n hn]
      constructor
      · rintro ⟨⟨hs,k⟩,m⟩
        refine ⟨hs,?_⟩
        intro i r eq
        have := k i r eq
        by_cases z : i=n
        · subst i; exact False.elim (m ⟨hs,r,eq⟩)
        omega
      · rintro ⟨hs,k⟩
        exact ⟨⟨hs,fun i j z => Nat.lt_succ_of_lt (k i j z)⟩,fun ⟨_,j,z⟩ => Nat.lt_irrefl _ (k n j z)⟩
    obtain ⟨T,p,r⟩ := ih (by omega) _ rest
    exact ⟨_,.next (.del U _ sub (.block a)) p,r⟩
def isSub : Node → Bool | base (.s _ _) => true | _ => false
def xy : Node → V | base v => v | box _ _ => .e 0 0
theorem encodedPath (e : Encoding t g S) : Path g S [] := by
  have all : Remains e S (bc t) := by
    intro x
    refine ⟨fun hx => ⟨hx,?_⟩,fun h => h.1⟩
    intro i j z
    have m := e.into _ hx
    rw [z] at m
    exact m.1
  obtain ⟨T,p,h⟩ := deleteBoxes e _ (Nat.le_refl _) S all
  let subs := T.filter (fun x => isSub (e.dec x))
  have core (x) (hx : x ∈ T) : x ∈ S ∧ ∃ v, e.dec x=base v := by
    obtain ⟨hs,k⟩ := (h x).mp hx
    refine ⟨hs,?_⟩
    cases z : e.dec x with
    | base u => exact ⟨_,rfl⟩
    | box i j => have := k _ _ z; omega
  have low : ∀ x ∈ subs, Low g T x := by
    intro x hx
    obtain ⟨xt,q⟩ := List.mem_filter.mp hx
    obtain ⟨xs,v,z⟩ := core x xt
    rw [z] at q
    cases v <;> simp [isSub] at q
    rename_i i r
    apply atMostTwo (ndI (g.nd _) _) (fun y => e.dec y = base (.o i r))
    have either (y) (hy : y ∈ inter (g.nb x) T) :
        e.dec y = base (.o i r) ∨ e.dec y = base (.o i (r+1)) := by
      obtain ⟨m,n⟩ := memI.mp hy
      obtain ⟨ys,u,k⟩ := core y n
      have a := (e.rows _ xs _ ys).mp m
      rw [z,k] at a
      rw [k]
      cases u <;> simp [wire,edge] at *
      omega
    intro y w hy hw eq
    have ey := either y hy
    have ew := either w hw
    have same : e.dec y=e.dec w := by
      rcases ey with a|a <;> rcases ew with b|b <;> simp_all
    have ys := (core y (memI.mp hy).2).1
    have ws := (core w (memI.mp hw).2).1
    exact (e.toFrom y ys).symm.trans ((congrArg e.enc same).trans (e.toFrom w ws))
  let D := diff T subs
  have plain (x) (hx : x ∈ D) : x ∈ S ∧ e.dec x=base (xy (e.dec x)) ∧ original (xy (e.dec x)) := by
    obtain ⟨xt,m⟩ := memD.mp hx
    obtain ⟨xs,v,z⟩ := core x xt
    have k : isSub (e.dec x) ≠ true := fun b => m (List.mem_filter.mpr ⟨xt,b⟩)
    rw [z] at k ⊢
    cases v <;> simp [isSub,original,xy,xs] at *
  have lattice : GridEdges g D (fun x => col (xy (e.dec x))) (fun x => row (xy (e.dec x))) := by
    constructor
    · intro a ha b hb he hf
      obtain ⟨as_,u,ua⟩ := plain a ha
      obtain ⟨bs,v,vb⟩ := plain b hb
      change col (xy (e.dec a)) = col (xy (e.dec b)) at he
      change row (xy (e.dec a)) = row (xy (e.dec b)) at hf
      have z : xy (e.dec a) = xy (e.dec b) := by
        generalize xy (e.dec a) = A at ua he hf ⊢
        generalize xy (e.dec b) = B at vb he hf ⊢
        cases A <;> cases B <;> simp [col,row,original] at * <;> omega
      have w := u.trans ((congrArg base z).trans v.symm)
      exact (e.toFrom _ as_).symm.trans ((congrArg e.enc w).trans (e.toFrom _ bs))
    · intro a ha b hb ab
      obtain ⟨as_,u,ua⟩ := plain a ha
      obtain ⟨bs,v,vb⟩ := plain b hb
      have w := (e.rows _ as_ _ bs).mp ab
      have j : edge (xy (e.dec a)) (xy (e.dec b)) :=
        by rw [u,v] at w; exact w
      dsimp only
      generalize xy (e.dec a) = A at ua j ⊢
      generalize xy (e.dec b) = B at vb j ⊢
      cases A <;> cases B <;> simp [col,row,original,edge] at * <;> omega
  exact p.chain ((peel low).chain (rectangular lattice))
theorem labelFree (e : Encoding t g S) :
    (residual g S).1=[] ∧ Verified g S [] (residual g S).2 ∧ ∃ c, Proper g S c := by
  obtain ⟨m,h⟩ := vacant (encodedPath e)
  have z := m _ (schedule g S).1
  exact ⟨z,by simpa only [z] using theoremNine g S,h⟩
#print axioms labelFree
end Red
