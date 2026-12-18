import Std
namespace Binary
abbrev Row := Nat → Bool
abbrev Val := Nat → Bool
def eval (x : Val) (r : Row) : Nat → Bool
  | 0 => r 0
  | n+1 => Bool.xor (eval x r n) (r (n+1) && x (n+1))
def sat (n : Nat) (rs : List Row) (x : Val) := ∀ r ∈ rs, eval x r n = false
def add (r p : Row) : Row := fun i => Bool.xor (r i) (p i)
theorem linear (x : Val) (r p : Row) (n : Nat) :
    eval x (add r p) n = Bool.xor (eval x r n) (eval x p n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [eval, ih,add] at *
    cases eval x r n <;> cases eval x p n <;> cases r (n+1) <;>
      cases p (n+1) <;> cases x (n+1) <;> rfl
def pivot (i : Nat) : List Row → Row
  | [] => fun _ => false
  | r::rs => if r i then r else pivot i rs
def cache (r : Row) (n : Nat) : Row :=
  let values := (List.range n).map r
  fun i => values[i]?.getD false
theorem cached (r : Row) (n k : Nat) (x : Val) (h : k<n) :
    eval x (cache r n) k = eval x r k := by
  have get (i : Nat) (hi : i<n) : cache r n i = r i := by
    simp [cache,List.getElem?_eq_getElem,hi]
  induction k with
  | zero => exact get 0 h
  | succ k ih => rw [eval,eval,ih (by omega),get _ h]
def reduce (i : Nat) (p r : Row) := if r i then cache (add r p) i else r
def lift (n : Nat) (p : Row) (x : Val) : Val :=
  let value := eval x p n
  fun j => if j=n+1 then value else x j
theorem earlier (n k : Nat) (p r : Row) (x : Val) (hk : k≤n) :
    eval (lift n p x) r k = eval x r k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [eval,eval,ih (by omega)]
    simp [lift,show k≠n by omega]
theorem back (n : Nat) (rs : List Row) (p : Row) (x : Val)
    (h : sat n (rs.map (reduce (n+1) p)) x) : sat (n+1) rs (lift n p x) := by
  intro r hr
  have he := h _ (List.mem_map_of_mem _ hr)
  rw [eval,earlier _ _ _ _ _ (by omega)]
  simp only [lift,if_true]
  cases u : r (n+1) <;> simp [reduce,u,cached,linear] at he ⊢
  all_goals cases a : eval x r n <;> cases b : eval x p n <;> simp_all
theorem selected (i : Nat) (rs : List Row) (r : Row) (hr : r ∈ rs) (h : r i=true) :
    pivot i rs ∈ rs ∧ pivot i rs i=true := by
  induction rs with
  | nil => simp at hr
  | cons t ts ih =>
    rw [pivot]
    split
    · exact ⟨by simp,by assumption⟩
    · rcases List.mem_cons.mp hr with he|he
      · subst r; contradiction
      · exact ⟨List.mem_cons_of_mem t (ih he).1,(ih he).2⟩
theorem down (n : Nat) (rs : List Row) (x : Val) (h : sat (n+1) rs x) :
    sat n (rs.map (reduce (n+1) (pivot (n+1) rs))) x := by
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  have a := h r hr
  rw [eval] at a
  cases he : r (n+1) with
  | false => simpa [reduce,he] using a
  | true =>
    obtain ⟨hp,hp'⟩ := selected _ _ _ hr he
    have b := h _ hp
    rw [eval,hp'] at b
    simp [reduce,he,cached,linear] at a b ⊢
    cases ha : eval x r n <;> cases hb : eval x (pivot (n+1) rs) n <;>
      cases hx : x (n+1) <;> simp_all
def solve : Nat → List Row → Option Val
  | 0, rs => if rs.all (fun r => !(r 0)) then some (fun _ => false) else none
  | n+1, rs =>
    let p := pivot (n+1) rs
    (solve n (rs.map (reduce (n+1) p))).map (lift n p)
def correct (n : Nat) (rs : List Row) : Option Val → Prop
  | none => ∀ x, ¬sat n rs x
  | some x => sat n rs x
theorem verified (n : Nat) (rs : List Row) : correct n rs (solve n rs) := by
  induction n generalizing rs with
  | zero =>
    rw [solve]
    split
    · simp_all [correct,sat,eval,List.all_eq_true]
    · simp_all [correct,sat,eval,List.all_eq_true]
  | succ n ih =>
    rw [solve]
    let p := pivot (n+1) rs
    have hh := ih (rs.map (reduce (n+1) p))
    cases he : solve n (rs.map (reduce (n+1) p)) with
    | none =>
      rw [he] at hh
      exact fun x hx => hh x (down n rs x hx)
    | some x =>
      rw [he] at hh
      exact back n rs p x hh
#print axioms verified
end Binary
