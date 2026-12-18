import Minimum
namespace Fast
open Binary Two
-- Store evaluated data in constructors before passing the next function on.
structure Box (α : Type) where
  get : α
  stamp : Nat
@[noinline] def row (i : Nat) (p r : Row) : Box Row :=
  if r i then
    let data := (List.range i).map (add r p)
    ⟨fun j => data[j]?.getD false,i⟩
  else ⟨r,i⟩
theorem row_eq (i : Nat) (p r : Row) : (row i p r).get = reduce i p r := by
  unfold row reduce; split <;> rfl
@[noinline] def select (i : Nat) : List Row → Box Row
  | [] => ⟨fun _ => false,i⟩
  | r::rs => if r i then ⟨r,i⟩ else select i rs
theorem select_eq (i : Nat) (rs : List Row) : (select i rs).get=pivot i rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [select,pivot]; split <;> first | rfl | exact ih
@[noinline] def insert (i : Nat) (p : Row) (x : Val) : Box Val :=
  let v := eval x p i
  ⟨fun j => if j=i+1 then v else x j,i⟩
def eliminate : Nat → List Row → Option (Box Val)
  | 0,rs => if rs.all (fun r => !(r 0)) then some ⟨fun _ => false,0⟩ else none
  | i+1,rs =>
    let p := (select (i+1) rs).get
    let rs' := (rs.map (row (i+1) p)).map Box.get
    (eliminate i rs').map (fun x => insert i p x.get)
theorem equal (i : Nat) (rs : List Row) : (eliminate i rs).map Box.get=solve i rs := by
  induction i generalizing rs with
  | zero => rw [eliminate,solve]; split <;> rfl
  | succ i ih =>
    rw [eliminate,solve]
    simp only [select_eq,List.map_map,Function.comp_def,row_eq]
    rw [← ih,Option.map_map,Option.map_map]
    rfl
variable {V E Q : Type} [DecidableEq V] (g : Data V E Q) (s : E → Bool)
@[noinline] def attach (z : State V) (e : E) : Box (State V) :=
  let a := z (g.src e)
  let b := z (g.dst e)
  let shift := a.2 + sign (s e) - b.2
  ⟨fun v =>
    let old := z v
    if old.1=b.1 then (a.1,(old.2+shift)%3) else old,0⟩
def assemble : List E → Box (State V)
  | [] => ⟨fun x => (x,0),0⟩
  | e::es => attach g s (assemble es).get e
theorem asm_eq (es : List E) : (assemble g s es).get=unionAll g s es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [assemble,unionAll,ih]; rfl
variable {n : Nat} (idx : Var E Q → Fin n)
def run (qs : List Q) (es : List E) :=
  (eliminate n (matrix g idx qs)).map fun x =>
    let z := assemble g (fun e => readBit idx x.get (.inl e)) es
    fun v => (z.get v).2%3
theorem run_eq (qs : List Q) (es : List E) : run g idx qs es=color g idx qs es := by
  unfold run color
  rw [← equal,Option.map_map]
  simp only [Function.comp_def,asm_eq]
theorem verified (qs : List Q) (es : List E) (vs : List V)
    (hq : ∀ q, q ∈ qs) (he : ∀ e, e ∈ es) (_hv : ∀ v, v ∈ vs)
    (inj : ∀ u v, idx u=idx v → u=v) (hp : primal g) (hg : pentagons g) :
    ((Cost.timed g idx qs es vs).1 = run g idx qs es ∧
     (Cost.timed g idx qs es vs).2 ≤ Cost.polynomial n qs.length es.length vs.length) ∧
    match run g idx qs es with
    | none => ∀ c, ¬listed g c
    | some c => listed g c ∧ ∀ x, 0≤c x ∧ c x<3 := by
  rw [run_eq]
  exact ⟨Cost.polynomialTime g idx qs es vs,proposition g idx qs es hq he inj hp hg⟩
#print axioms verified
end Fast
