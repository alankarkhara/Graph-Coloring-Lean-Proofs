import Solver
import Affine
namespace Binary
def bit (i : Nat) : Row := fun j => decide (j=i)
theorem bitval (x : Val) (i n : Nat) (hi : i≤n) (hp : i>0) :
    eval x (bit i) n = x i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [eval]
    by_cases he : i=n+1
    · have hz (k : Nat) (hk : k<i) : eval x (bit i) k=false := by
        induction k with
        | zero => simp [eval,bit,show 0≠i by omega]
        | succ k ih' => rw [eval,ih' (by omega)]; simp [bit,show k+1≠i by omega]
      rw [hz _ (by omega),he]
      simp [bit]
    · rw [ih (by omega)]
      simp [bit,Ne.symm he]
def constRow (v : Bool) : Row := fun i => if i=0 then v else false
theorem constval (x : Val) (v : Bool) (n : Nat) : eval x (constRow v) n = v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eval,ih]; simp [constRow]
end Binary
namespace Two
open Binary
variable {V E Q : Type} {n : Nat}
abbrev Var (E Q : Type) := Sum E (Sum Q Q)
variable (g : Data V E Q) (idx : Var E Q → Fin n)
def readBit (x : Val) (v : Var E Q) := x ((idx v).val+1)
def varRow (v : Var E Q) := bit ((idx v).val+1)
def equation (q : Q) (i : Pos) :=
  let u := decide (i=g.pick q false)
  let v := decide (i=g.pick q true)
  add (add (varRow idx (.inl (g.arc q i))) (constRow (g.rev q i)))
    (add (varRow idx (.inr (.inl q))) (add (constRow u)
      (if Bool.xor u v then varRow idx (.inr (.inr q)) else constRow false)))
def positions : List Pos := [0,1,2,3,4]
theorem complete : ∀ i : Pos, i ∈ positions := by decide
def matrix (qs : List Q) :=
  qs.bind (fun q => (positions).map (equation g idx q))
theorem compiles (qs : List Q) (all : ∀ q, q ∈ qs) (x : Val) :
    sat n (matrix g idx qs) x ↔ system g (fun e => readBit idx x (.inl e))
      (fun q => readBit idx x (.inr (.inl q))) (fun q => readBit idx x (.inr (.inr q))) := by
  have hv (v : Var E Q) : eval x (varRow idx v) n = readBit idx x v :=
    bitval x _ _ (idx v).isLt (by omega)
  have eq (q : Q) (i : Pos) : eval x (equation g idx q i) n=false ↔
      Bool.xor (readBit idx x (.inl (g.arc q i))) (g.rev q i) =
      Bool.xor (readBit idx x (.inr (.inl q)))
      (line (decide (i=g.pick q false)) (decide (i=g.pick q true))
        (readBit idx x (.inr (.inr q)))) := by
    simp only [equation,linear,hv,constval,line]
    cases decide (i=g.pick q false) <;> cases decide (i=g.pick q true) <;>
      simp [hv,constval,Bool.xor] <;> cases readBit idx x (.inl (g.arc q i)) <;> cases g.rev q i <;> cases readBit idx x (.inr (.inl q)) <;> cases readBit idx x (.inr (.inr q)) <;> decide
  simp [sat,matrix,List.mem_bind,complete,all,eq,system,oriented]
  constructor
  · exact fun h q i => (eq q i).mp (h _ q i rfl)
  · rintro h _ q i rfl
    exact (eq q i).mpr (h q i)
theorem decideLists (qs : List Q) (all : ∀ q, q ∈ qs)
    (inj : ∀ u v, idx u=idx v → u=v) (hg : spans g) :
    (∃ c s, integrates g s c ∧ respects g s) ↔ (solve n (matrix g idx qs)).isSome=true := by
  rw [reduction g hg]
  have h := verified n (matrix g idx qs)
  cases he : solve n (matrix g idx qs) with
  | none =>
    rw [he] at h
    constructor
    · rintro ⟨s,a,t,hs⟩
      let f : Var E Q → Bool := fun v => match v with | .inl e => s e | .inr (.inl q) => a q | .inr (.inr q) => t q
      let x : Val := fun j => @decide (∃ v, (idx v).val+1=j ∧ f v=true) (Classical.propDecidable _)
      have hx : readBit idx x = f := by
        funext v
        apply Bool.eq_iff_iff.mpr
        simp only [readBit,x,decide_eq_true_eq]
        constructor
        · rintro ⟨w,hw,ht⟩
          have := inj w v (Fin.ext (by omega))
          exact this ▸ ht
        · exact fun ht => ⟨v,rfl,ht⟩
      apply False.elim
      apply h x
      rw [compiles g idx qs all,hx]
      exact hs
    · simp
  | some x =>
    rw [he] at h
    exact ⟨fun _ => rfl,fun _ => ⟨_,_,_,(compiles g idx qs all x).mp h⟩⟩
#print axioms decideLists
end Two
