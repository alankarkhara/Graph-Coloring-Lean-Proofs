import Rank7
namespace Grid
open Node
variable {t : Nat}
theorem chooseAdj (g : Geometry t) : ∃ f : Node → List Node,
    (∀ x, (f x).length=4) ∧
    ∀ x y, liveN t x → liveN t y → WN t x y → y ∈ f x := by
  have h (x : Node) : ∃ l : List Node, l.length=4 ∧ (liveN t x → ∀ y, nbr t x y → y ∈ l) := by
    by_cases k : liveN t x
    · obtain ⟨l,_,n,m⟩ := g.regular x k
      exact ⟨l,n,fun _ y u => (m y).mpr u⟩
    exact ⟨[x,x,x,x],rfl,fun a => (k a).elim⟩
  exact ⟨fun x => Classical.choose (h x),fun x => (Classical.choose_spec (h x)).1,
    fun x y a b e => (Classical.choose_spec (h x)).2 a y ⟨b,e⟩⟩
def walks (f : Node → List Node) : Nat → Node → List (List Node)
| 0,x => [[x]]
| n+1,x => (f x).bind (fun y => (walks f n y).map (List.cons x))
theorem bindLength {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x, (f x).length=k) : (l.bind f).length=l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.bind_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
theorem walkCover (g : Geometry t) :
    ∃ l : List (List Node), l.length=(vertices t).length*256 ∧
    ∀ a b c d e, liveN t a → liveN t b → liveN t c → liveN t d → liveN t e →
    WN t a b → WN t b c → WN t c d → WN t d e → [a,b,c,d,e] ∈ l := by
  obtain ⟨f,z,h⟩ := chooseAdj g
  have len (k : Nat) (x : Node) : (walks f k x).length=4^k := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [walks,bindLength _ _ (4^k) (by intro y; rw [List.length_map,ih]),z,Nat.pow_succ,Nat.mul_comm]
  refine ⟨(vertices t).bind (walks f 4),bindLength _ _ _ (len 4),?_⟩
  intro a b c d e A B C D E u v w y
  refine List.mem_bind.mpr ⟨a,(g.complete a).mpr A,?_⟩
  rw [walks]
  refine List.mem_bind.mpr ⟨b,h a b A B u,List.mem_map.mpr ⟨[b,c,d,e],?_,rfl⟩⟩
  rw [walks]
  refine List.mem_bind.mpr ⟨c,h b c B C v,List.mem_map.mpr ⟨[c,d,e],?_,rfl⟩⟩
  rw [walks]
  refine List.mem_bind.mpr ⟨d,h c d C D w,List.mem_map.mpr ⟨[d,e],?_,rfl⟩⟩
  rw [walks]
  exact List.mem_bind.mpr ⟨e,h d e D E y,List.mem_map.mpr ⟨[e],by simp [walks],rfl⟩⟩
theorem finiteCover {α β : Type} (f : α → β) (inj : ∀ x y, f x=f y → x=y)
    (w : List β) : ∃ l : List α, l.length≤w.length ∧ ∀ x, f x ∈ w → x ∈ l := by
  induction w with
  | nil => exact ⟨[],by simp⟩
  | cons a w ih =>
    obtain ⟨l,k,h⟩ := ih
    by_cases s : ∃ x, f x=a
    · obtain ⟨x,rfl⟩ := s
      refine ⟨x::l,by simpa using k,?_⟩
      intro y m
      exact List.mem_cons.mpr ((List.mem_cons.mp m).imp (inj y x) (h y))
    refine ⟨l,by simp; omega,?_⟩
    intro y m
    exact h y ((List.mem_cons.mp m).resolve_left (fun e => s ⟨y,e⟩))
theorem finiteLive (g : Geometry t) :
    ∃ l : List (LiveRing t), l.length≤(vertices t).length*256 ∧ ∀ p, p ∈ l := by
  obtain ⟨w,k,h⟩ := walkCover g
  obtain ⟨l,d,u⟩ := finiteCover (nodes (t:=t)) (fun _ _ => nodesInj) w
  rw [k] at d
  refine ⟨l,d,?_⟩
  rintro ⟨⟨a,b,c,d,e,⟨A,B,C,D,_,_⟩,_⟩,v⟩
  apply u
  exact h a b c d e (v _ (by simp [trace])) (v _ (by simp [trace])) (v _ (by simp [trace]))
    (v _ (by simp [trace])) (v _ (by simp [trace])) A B C D
abbrev CoreRing (t : Nat) := {q : Ring // ∀ x ∈ q.seq, live t x}
def coreNodes (p : CoreRing t) := p.val.seq.map base
theorem finiteCore (g : Geometry t) :
    ∃ l : List (CoreRing t), l.length≤(vertices t).length*256 ∧ ∀ p, p ∈ l := by
  obtain ⟨w,k,h⟩ := walkCover g
  have inj (x y : CoreRing t) (e : coreNodes x=coreNodes y) : x=y := by
    obtain ⟨⟨a,b,c,d,z,_,_,_,_,_,_⟩,_⟩ := x
    obtain ⟨⟨f,j,i,m,n,_,_,_,_,_,_⟩,_⟩ := y
    simp [coreNodes,Ring.seq] at e
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e
    rfl
  obtain ⟨l,d,u⟩ := finiteCover _ inj w
  rw [k] at d
  refine ⟨l,d,?_⟩
  rintro ⟨⟨a,b,c,d,e,A,B,C,D,_,_⟩,v⟩
  apply u
  exact h (base a) (base b) (base c) (base d) (base e) (v _ (by simp [Ring.seq]))
    (v _ (by simp [Ring.seq])) (v _ (by simp [Ring.seq])) (v _ (by simp [Ring.seq]))
    (v _ (by simp [Ring.seq])) A B C D
end Grid
