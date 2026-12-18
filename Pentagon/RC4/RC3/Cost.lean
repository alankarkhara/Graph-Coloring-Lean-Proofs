import Proposition
import Construct
namespace Cost
open Binary
-- Counts logical row probes, coefficient reads/writes and back substitution
-- operations. Input and output use indexed tables. Caching a row materializes
-- its surviving coefficients once. Each reduction probes its leading bit.
def scan (i : Nat) : List Row → Nat
  | [] => 0
  | r::rs => 1 + if r i then 0 else scan i rs
def update (i : Nat) : List Row → Nat
  | [] => 0
  | r::rs => (if r i then 1+4*i else 1) + update i rs
theorem scanBound (i : Nat) (rs : List Row) : scan i rs ≤ rs.length := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih => rw [scan,List.length_cons]; split <;> omega
theorem updateBound (i : Nat) (rs : List Row) :
    update i rs ≤ rs.length*(1+4*i) := by
  induction rs with
  | nil => simp [update]
  | cons r rs ih => rw [update,List.length_cons,Nat.succ_mul rs.length]; split <;> omega
def measured : Nat → List Row → Option Val × Nat
  | 0, rs => (if rs.all (fun r => !(r 0)) then some (fun _ => false) else none,rs.length+1)
  | i+1, rs =>
    let p := pivot (i+1) rs
    let t := measured i (rs.map (reduce (i+1) p))
    (t.1.map (lift i p),t.2 + scan (i+1) rs + update (i+1) rs +
       if t.1.isSome then 4*(i+1)+2 else 1)
theorem same (n : Nat) (rs : List Row) : (measured n rs).1 = solve n rs := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih => simp only [measured,solve,ih]
def per (n m : Nat) := m + m*(1+4*n) + 4*n+2
theorem bounded (N n : Nat) (hn : n≤N) (rs : List Row) :
    (measured n rs).2 ≤ (n+1)*per N rs.length := by
  induction n generalizing rs with
  | zero => simp [measured,per]; omega
  | succ n ih =>
    have h := ih (by omega) (rs.map (reduce (n+1) (pivot (n+1) rs)))
    rw [List.length_map] at h
    have ha := scanBound (n+1) rs
    have hu := Nat.le_trans (updateBound (n+1) rs)
      (Nat.mul_le_mul_left rs.length (show 1+4*(n+1)≤1+4*N by omega))
    rw [Nat.succ_mul]
    simp only [measured]
    unfold per at *
    split <;> omega
open Two
variable {V E Q : Type} (g : Data V E Q) {n : Nat} (idx : Var E Q → Fin n)
theorem rowCount (qs : List Q) : (matrix g idx qs).length = 5*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    unfold matrix at *
    rw [List.bind_cons,List.length_append,List.length_map,ih,List.length_cons]
    simp [positions]; omega
-- Each edge merge probes two old component entries. A probe follows
-- at most one predecessor per earlier merge. Final output probes once per vertex.
def mergeSteps : Nat → Nat
  | 0 => 0
  | k+1 => mergeSteps k + 2*(k+1)+1
theorem mergeBound (m : Nat) : mergeSteps m ≤ m*(m+2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [mergeSteps,Nat.succ_mul m,show m+1+2=m+2+1 by omega,Nat.mul_succ m (m+2)]
    omega
def polynomial (n q m v : Nat) :=
  5*q + (n+1)*per n (5*q) + m*(m+2) + v*(m+1)
variable [DecidableEq V]
def timed (qs : List Q) (es : List E) (vs : List V) :=
  let t := measured n (matrix g idx qs)
  let c := t.1.map fun x =>
    let z := unionAll g (fun e => readBit idx x (.inl e)) es
    fun v => (z v).2%3
  (c,5*qs.length + t.2 + if t.1.isSome then mergeSteps es.length + vs.length*(es.length+1) else 0)
theorem polynomialTime (qs : List Q) (es : List E) (vs : List V) :
    (timed g idx qs es vs).1 = color g idx qs es ∧
    (timed g idx qs es vs).2 ≤ polynomial n qs.length es.length vs.length := by
  have h := bounded n n (Nat.le_refl _) (matrix g idx qs)
  rw [rowCount] at h
  have := mergeBound es.length
  constructor
  · simp only [timed,color,same]
  · simp only [timed,polynomial]
    split <;> omega
theorem linearTime (b : Nat) (hb : 2≤b) (blockCost : Nat) :
    Layout.Coloring b (Chain.build b b).state ∧
    (Chain.build b b).steps * blockCost ≤ (30*b-12)*blockCost := by
  obtain ⟨h,hs,_⟩ := Chain.algorithm b
  exact ⟨h,Nat.mul_le_mul_right _ (by omega)⟩
#print axioms polynomialTime
#print axioms linearTime
end Cost
