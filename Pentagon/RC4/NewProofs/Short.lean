import Full
namespace Grid
open V Node
set_option maxHeartbeats 2000000
variable {t b : Nat} (d : Layout t b)
def listed (i : Nat) :=
  (∃ k j, d.group i = Zone.strip k j ∧
    ∀ a, a<6 → ∃ r, d.endpoint i a=s k r ∧ 3*j≤r ∧ r≤3*j+2) ∨
  (d.group i = Zone.rim ∧
    ((∃ r, (r=0 ∨ r=6*t) ∧ ∀ a, a<6 → ∃ k, d.endpoint i a=e k r ∨ d.endpoint i a=o k r) ∨
     (∃ k, (k=0 ∨ k=3*t+2) ∧ ∀ a, a<6 → ∃ r, d.endpoint i a=e k r)))
theorem short (h : ∀ i, i<b → listed d i) : Short d := by
  intro i hi a ha c hc v u w ne
  rcases h i hi with ⟨k,j,hg,m⟩|⟨hg,⟨r,hr,m⟩|⟨k,hk,m⟩⟩
  · obtain ⟨r,er,l,rh⟩ := m a ha
    obtain ⟨p,ep,q,ph⟩ := m c hc
    rw [er,ep] at ne
    rw [er] at u; rw [ep] at w; rw [hg]
    cases v <;> simp [zone,edge] at * <;> omega
  · obtain ⟨k,ek⟩ := m a ha
    obtain ⟨j,ej⟩ := m c hc
    rw [hg]
    rcases ek with ek|ek <;> rcases ej with ej|ej <;> rw [ek,ej] at ne <;>
      rw [ek] at u <;> rw [ej] at w <;> cases v <;> simp [zone,edge] at * <;> omega
  · obtain ⟨r,er⟩ := m a ha
    obtain ⟨p,ep⟩ := m c hc
    rw [er,ep] at ne
    rw [er] at u; rw [ep] at w; rw [hg]
    cases v <;> simp [zone,edge] at * <;> omega
def color (u : State) : Node → Nat
| base v => (paint u.core v).val
| box i a => (u.blocks i)[a]!
structure Pentagon where
  a : Node
  c : Node
  e : Node
  f : Node
  z : Node
  valid : loop5 d a c e f z
  ids : ∀ i j, box i j ∈ [a,c,e,f,z] → i<b
def trace (q : Pentagon d) := [q.a,q.c,q.e,q.f,q.z]
theorem guard (h : Short d) (q : Pentagon d) :
    ∃ p : Pin, ∀ s u : State, holds d s.core u.core p →
    (∀ i, i=number b p → u.blocks i=s.blocks i) →
    (trace d q).map (color u)=(trace d q).map (color s) := by
  rcases q with ⟨a,c,e,f,z,v,ids⟩
  have covered (i : Nat) (k : ∀ x ∈ [a,c,e,f,z], belt d i x) :
      ∀ s u : State, holds d s.core u.core (.attach i) →
      (∀ j, j=number b (.attach i) → u.blocks j=s.blocks j) →
      [a,c,e,f,z].map (color u)=[a,c,e,f,z].map (color s) := by
    intro s u w m
    apply List.map_congr_left
    intro x hx
    have hz := k x hx
    cases x with
    | base y => exact congrArg Fin.val (w _ hz)
    | box j l =>
      have eq : i=j := hz
      subst j
      simp [color,m i rfl]
  rcases classify d h a c e f z v with ⟨i,_,k⟩|⟨a1,c1,e1,f1,z1⟩|⟨i,k⟩
  · exact ⟨.attach i,covered i (by simpa [List.forall_mem_cons] using k)⟩
  · cases a <;> simp [coreOnly] at a1
    cases c <;> simp [coreOnly] at c1
    cases e <;> simp [coreOnly] at e1
    cases f <;> simp [coreOnly] at f1
    cases z <;> simp [coreOnly] at z1
    obtain ⟨ab,bc,cd,de,ea,nd⟩ := v
    rename_i u1 u2 u3 u4 u5
    let r : Ring := ⟨u1,u2,u3,u4,u5,ab,bc,cd,de,ea,by simpa using nd⟩
    refine ⟨.face r,?_⟩
    intro s u k _
    have eq := congrArg (List.map Fin.val) (show r.seq.map (paint u.core) = r.seq.map (paint s.core) from k)
    exact eq
  · refine ⟨.attach i,covered i ?_⟩
    intro x hx
    obtain ⟨j,rfl⟩ := k x hx
    exact rfl
end Grid
