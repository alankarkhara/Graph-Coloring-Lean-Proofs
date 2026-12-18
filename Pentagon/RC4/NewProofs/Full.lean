import Product7
namespace Grid
open V
set_option maxHeartbeats 3000000
inductive Node where
| base (v : V)
| box (i a : Nat)
deriving DecidableEq
open Node
variable {t b : Nat} (d : Layout t b)
def joinAt (v : V) (i a : Nat) := i<b ∧ a<6 ∧ d.endpoint i a=v
def wire : Node → Node → Prop
| base v, base u => edge v u
| box i a, box k j => i=k ∧ ((a,j) ∈ Wide.edges ∨ (j,a) ∈ Wide.edges)
| box i a, base v | base v, box i a => joinAt d v i a
def belt (i : Nat) : Node → Prop
| base v => zone t (d.group i) v
| box j _ => i=j
def confined (a c e f h : Node) :=
  ∃ i, i<b ∧ belt d i a ∧ belt d i c ∧ belt d i e ∧ belt d i f ∧ belt d i h
theorem confined.rot {a c e f h : Node} (k : confined d c e f h a) : confined d a c e f h := by
  obtain ⟨i,j,l,m,n,o,p⟩ := k
  exact ⟨i,j,p,l,m,n,o⟩
def Short := ∀ i, i<b → ∀ j, j<6 → ∀ k, k<6 → ∀ v, edge (d.endpoint i j) v →
  edge v (d.endpoint i k) → d.endpoint i j ≠ d.endpoint i k → zone t (d.group i) v
theorem portZone {i j : Nat} {v : V} (h : joinAt d v i j) : zone t (d.group i) v := by
  rw [←h.2.2]; exact d.sites i h.1 j h.2.1
theorem atJoin (short : Short d) (v : V) (i j : Nat) (x y z : Node)
    (h : joinAt d v i j) (a : wire d (box i j) x) (c : wire d x y)
    (e : wire d y z) (f : wire d z (base v)) (ne : base v ≠ x) (ny : base v ≠ y) :
    confined d (base v) (box i j) x y z := by
  refine ⟨i,h.1,portZone d h,rfl,?_⟩
  cases x with
  | base w =>
    change joinAt d w i j at a
    exact False.elim (ne (congrArg base (h.2.2.symm.trans a.2.2)))
  | box k r =>
    obtain ⟨rfl,_⟩ := a
    refine ⟨rfl,?_⟩
    cases y with
    | base u =>
      change joinAt d u i r at c
      refine ⟨portZone d c,?_⟩
      cases z with
      | box m p =>
        change joinAt d u m p at e
        change joinAt d v m p at f
        exact False.elim (ny (congrArg base (f.2.2.symm.trans e.2.2)))
      | base w =>
        apply short i h.1 r c.2.1 j h.2.1 w
        · rw [c.2.2]; exact e
        · rw [h.2.2]; exact f
        · rw [h.2.2,c.2.2]; exact fun eq => ny (congrArg base eq.symm)
    | box m p =>
      obtain ⟨rfl,_⟩ := c
      refine ⟨rfl,?_⟩
      cases z with
      | box k r => exact e.1
      | base w => exact portZone d e
def coreOnly : Node → Prop | base _ => True | box _ _ => False
def loop5 (a c e f h : Node) :=
  wire d a c ∧ wire d c e ∧ wire d e f ∧ wire d f h ∧ wire d h a ∧ [a,c,e,f,h].Nodup
theorem loop5.rot {a c e f h : Node} (p : loop5 d a c e f h) : loop5 d c e f h a := by
  obtain ⟨u,v,w,s,k,n⟩ := p
  exact ⟨v,w,s,k,u,(List.perm_middle (l₁:=[c,e,f,h]) (l₂:=[]) (a:=a)).nodup_iff.mpr n⟩
theorem cont (h : Short d) (a c e f z : Node) (q : loop5 d a c e f z)
    (k : ¬confined d a c e f z) (m : coreOnly a) : coreOnly c := by
  cases a with
  | box => contradiction
  | base v =>
    cases c with
    | base => trivial
    | box i j =>
      obtain ⟨r,s,t,u,w,n⟩ := q
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at n
      exact k (atJoin d h v i j _ _ _ r s t u w n.1.2.1 n.1.2.2.1)
theorem classify (h : Short d) (a c e f z : Node) (q : loop5 d a c e f z) :
    confined d a c e f z ∨ (coreOnly a ∧ coreOnly c ∧ coreOnly e ∧ coreOnly f ∧ coreOnly z) ∨
    (∃ i, ∀ x ∈ [a,c,e,f,z], ∃ j, x=box i j) := by
  by_cases k : confined d a c e f z
  · exact .inl k
  have ka := cont d h _ _ _ _ _ q k
  have kc := cont d h _ _ _ _ _ (loop5.rot d q) (fun t => k (confined.rot d t))
  have ke := cont d h _ _ _ _ _ (loop5.rot d (loop5.rot d q))
    (fun t => k (confined.rot d (confined.rot d t)))
  have kf := cont d h _ _ _ _ _ (loop5.rot d (loop5.rot d (loop5.rot d q)))
    (fun t => k (confined.rot d (confined.rot d (confined.rot d t))))
  have kz := cont d h _ _ _ _ _ (loop5.rot d (loop5.rot d (loop5.rot d (loop5.rot d q))))
    (fun t => k (confined.rot d (confined.rot d (confined.rot d (confined.rot d t)))))
  right
  by_cases m : coreOnly a
  · exact .inl ⟨m,ka m,kc (ka m),ke (kc (ka m)),kf (ke (kc (ka m)))⟩
  right
  have uz := mt kz m
  have uf := mt kf uz
  have ue := mt ke uf
  have uc := mt kc ue
  cases a <;> simp [coreOnly] at m
  cases c <;> simp [coreOnly] at uc
  cases e <;> simp [coreOnly] at ue
  cases f <;> simp [coreOnly] at uf
  cases z <;> simp [coreOnly] at uz
  simp only [loop5,wire] at q
  obtain ⟨⟨rfl,_⟩,⟨rfl,_⟩,⟨rfl,_⟩,⟨rfl,_⟩,_⟩ := q
  simp [List.forall_mem_cons]
end Grid
