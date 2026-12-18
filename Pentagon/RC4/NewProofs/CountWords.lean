import Normal
namespace Grid
open Five
set_option maxHeartbeats 1800000
abbrev Digits := Nat → Index
def vectors : List Nat → List Digits
| [] => [fun _ => 0]
| i::l => (vectors l).bind fun d =>
    ([0,1,2,3,4] : List Index).map fun a j => if j=i then a else d j
theorem vecLength (l : List Nat) : (vectors l).length=5^l.length := by
  induction l with
  | nil => simp [vectors]
  | cons x l ih =>
    let f := fun d : Digits => ([0,1,2,3,4] : List Index).map fun a j => if j=x then a else d j
    have count (r : List Digits) : (r.bind f).length=r.length*5 := by
      induction r with
      | nil => simp
      | cons a r k =>
        rw [List.bind_cons,List.length_append,k,List.length_cons,Nat.succ_mul]
        simp [f,Nat.add_comm]
    rw [vectors,List.length_cons,Nat.pow_succ,←ih]
    exact count _
def injOn {α β : Type} (f : α → β) (l : List α) :=
  ∀ a ∈ l, ∀ b ∈ l, f a=f b → a=b
theorem ndImage {α β : Type} (l : List α) (f : α → β) (n : l.Nodup) (h : injOn f l) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp n
    refine List.nodup_cons.mpr ⟨?_,ih v (fun i hi j hj => h i (by simp [hi]) j (by simp [hj]))⟩
    intro k
    obtain ⟨x,hx,e⟩ := List.mem_map.mp k
    exact u ((h x (by simp [hx]) a (by simp) e) ▸ hx)
theorem cart {α β γ : Type} (l : List α) (r : List β) (f : α → β → γ)
    (n : l.Nodup) (m : r.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, ∀ i ∈ r, ∀ j ∈ r, f a i=f b j → a=b ∧ i=j) :
    (l.bind fun a => r.map (f a)).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨na,n⟩ := List.nodup_cons.mp n
    rw [List.bind_cons]
    apply List.pairwise_append.mpr
    refine ⟨ndImage r _ m (fun i hi j hj e => (h a (by simp) a (by simp) i hi j hj e).2),
      ih n (fun x hx y hy => h x (by simp [hx]) y (by simp [hy])),?_⟩
    intro u hu v hv e
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,hb,z⟩ := List.mem_bind.mp hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp z
    exact na ((h a (by simp) b (by simp [hb]) i hi j hj e).1.symm ▸ hb)
theorem dataVec (l : List Nat) (nd : l.Nodup) :
    (vectors l).Nodup ∧ ∀ a ∈ vectors l, ∀ b ∈ vectors l, (∀ i ∈ l, a i=b i) → a=b := by
  induction l with
  | nil => simp [vectors]
  | cons x l ih =>
    obtain ⟨hx,n⟩ := List.nodup_cons.mp nd
    obtain ⟨m,k⟩ := ih n
    rw [vectors]
    constructor
    · apply cart _ _ _ m (by decide)
      intro a ha b hb i _ j _ e
      refine ⟨k a ha b hb ?_,by simpa using congrFun e x⟩
      intro y hy
      have z : y≠x := fun r => hx (r ▸ hy)
      simpa [z] using congrFun e y
    · intro a ha b hb e
      obtain ⟨u,hu,iu⟩ := List.mem_bind.mp ha
      obtain ⟨v,hv,iv⟩ := List.mem_bind.mp hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp iu
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp iv
      have z : i=j := by simpa using e x (by simp)
      have w : u=v := by
        apply k _ hu _ hv
        intro y hy
        have ne : y≠x := fun r => hx (r ▸ hy)
        simpa [ne] using e y (by simp [hy])
      rw [z,w]
def projection (t : Nat) (l r : List Nat) (s : State) :=
  (l.map (code t s),r.map (fun i => signature (s.blocks i)))
theorem manySignatures {t : Nat} (ht : t>0) (pins : List (Pentagon (layout t)))
    (s : State) (hs : good (layout t) s) :
    ∃ (l r : List Nat) (us : List State), (∀ u ∈ us, good (layout t) u ∧ keepsPins pins s u) ∧
      (us.map (projection t l r)).Nodup ∧
      5^(t*t-pins.length+(bc t-pins.length)) ≤ us.length ∧
      (∀ i ∈ l, i<t*t) ∧ (∀ i ∈ r, i<bc t) := by
  have sh := short (layout t) (fun i _ => placed t i)
  obtain ⟨l,r,F,n,m,a,b,hl,hr,k,p⟩ := independent (layout t) ht (tags sh pins) s hs
  simp only [tags,List.length_map] at a b
  refine ⟨l,r,(vectors l).bind (fun u => (vectors r).map (F u)),?_,?_,?_,hl,hr⟩
  · intro u hu
    obtain ⟨x,_,z⟩ := List.mem_bind.mp hu
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp z
    exact ⟨(k x y).1,transferPins sh (k x y).2.1⟩
  · have eq (w : List Digits) :
        (w.bind fun u => (vectors r).map (F u)).map (projection t l r) =
        w.bind fun u => (vectors r).map (fun v => projection t l r (F u v)) := by
      induction w with
      | nil => rfl
      | cons x w ih => rw [List.bind_cons,List.bind_cons,List.map_append,List.map_map,ih]; rfl
    rw [eq]
    apply cart _ _ _ (dataVec l n).1 (dataVec r m).1
    intro x hx y hy i hi j hj e
    obtain ⟨u,v⟩ := Prod.mk.inj e
    have z := (dataVec l n).2 x hx y hy (by
      intro q hq
      apply Fin.ext
      rw [←(k x i).2.2 q hq,←(k y j).2.2 q hq]
      exact List.map_inj_left.mp u _ hq)
    subst y
    exact ⟨rfl,(dataVec r m).2 i hi j hj (fun q hq => p x i j q hq (List.map_inj_left.mp v _ hq))⟩
  · have count (w : List Digits) :
        (w.bind fun u => (vectors r).map (F u)).length=w.length*(vectors r).length := by
      induction w with
      | nil => simp
      | cons _ _ ih => rw [List.bind_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [count,vecLength,vecLength,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms manySignatures
end Grid
