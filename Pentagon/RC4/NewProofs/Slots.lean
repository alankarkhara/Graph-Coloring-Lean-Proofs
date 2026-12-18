import Connected7
namespace Grid
open Node V
set_option maxHeartbeats 3500000
def p0 (z a : Nat) := if z=0 then [0,3,5,1,4,2][a]! else [0,2,4,1,3,5][a]!
def ind (z a : Nat) := if z=0 then [0,3,5,1,4,2][a]! else off a
theorem finitePorts : (List.range 6).all (fun a =>
    [0,1].all (fun z => decide (p0 z a<6 ∧ ind z a<6 ∧ p0 z (ind z a)=a ∧
     ind z (p0 z a)=a ∧ (z=0 → doubled a=ind z a-1)))) = true := by decide
theorem ports (z a : Nat) (h : a<6) :
    p0 z a<6 ∧ ind z a<6 ∧ p0 z (ind z a)=a ∧ ind z (p0 z a)=a ∧ (z=0 → doubled a=ind z a-1) := by
  have k := List.all_eq_true.mp finitePorts _ (List.mem_range.mpr h)
  by_cases e : z=0
  · subst z; exact of_decide_eq_true (List.all_eq_true.mp k 0 (by simp))
  · simpa [p0,ind,e] using of_decide_eq_true (List.all_eq_true.mp k 1 (by simp))
def ri (t : Nat) (rev : Bool) (p : Nat) :=
  box (ic t+(if rev then 2*t+1 else 0)+p/6) (p0 (p/6) (p%6))
def point (t : Nat) (rev : Bool) (p : Nat) : V :=
  if p < 6*t+6 then
    hor (if rev then 6*t else 0) (if rev then 6*t+4-(p-1) else p-1)
  else e (if rev then 0 else 3*t+2) (if rev then 6*t-(p-(6*t+6)) else p-(6*t+6))
theorem encodeRim (t k a : Nat) (hk : k<4*t+2) (ha : a<6) :
    let z := side t k
    let p := 6*z+ind z a
    let rev := decide (2*t+1≤k)
    p<12*t+6 ∧ ri t rev p=box (ic t+k) a ∧ rimEnd t k a=point t rev p := by
  have c := ports (side t k) a ha
  have l : side t k ≤ 2*t := by unfold side; split <;> omega
  dsimp only
  refine ⟨by omega,?_,?_⟩
  · unfold ri
    rw [show (6*side t k+ind (side t k) a)/6=side t k by omega,
      show (6*side t k+ind (side t k) a)%6=ind (side t k) a by omega,c.2.2.1]
    congr 1
    unfold side
    split <;> split <;> simp_all <;> omega
  · dsimp only [rimEnd,point]
    by_cases e : side t k=0
    · simp [e,show ind 0 a<6 from (ports 0 a ha).2.1,(ports 0 a ha).2.2.2.2 rfl,
        show ind 0 a<6*t+6 by have := ports 0 a ha; omega]
    have j : ind (side t k) a = off a := if_neg e
    simp only [if_neg e,j]
    split
    · rename_i m
      rw [if_pos (show 6*side t k+off a<6*t+6 by omega),show 6*side t k-1+off a=6*side t k+off a-1 by omega]
    · rename_i m
      rw [if_neg (show ¬6*side t k+off a<6*t+6 by omega),show 6*(side t k-(t+1))+off a=6*side t k+off a-(6*t+6) by omega]
def Hook (t : Nat) (v : V) (x : Node) :=
  ∃ i a, i<bc t ∧ a<6 ∧ site t i a=v ∧ x=box i a
theorem decodeRim (t : Nat) (rev : Bool) (p : Nat) (hp : p<12*t+6) :
    Hook t (point t rev p) (ri t rev p) := by
  let k := (if rev then 2*t+1 else 0)+p/6
  let a := p0 (p/6) (p%6)
  have hk : k<4*t+2 := by dsimp [k]; split <;> omega
  have ha := ports (p/6) (p%6) (by omega)
  have z : side t k=p/6 := by dsimp [side,k]; cases rev <;> simp <;> first | omega | (split <;> omega)
  have w : decide (2*t+1≤k)=rev := by dsimp [k]; cases rev <;> simp <;> omega
  have eq := encodeRim t k a hk ha.1
  dsimp only at eq
  have m := eq.2.2
  rw [z,w,show ind (p/6) a=p%6 from ha.2.2.2.1,show 6*(p/6)+p%6=p by omega] at m
  exact ⟨ic t+k,a,by unfold bc; omega,ha.1,by rw [site,if_neg (by omega),Nat.add_sub_cancel_left,m],by simp [ri,k,a,Nat.add_assoc]⟩
theorem riInj {t p q : Nat} {r s : Bool} (a : p<12*t+6) (b : q<12*t+6) (e : ri t r p=ri t s q) :
    r=s ∧ p=q := by
  obtain ⟨h,k⟩ := box.inj e
  have m : r=s ∧ p/6=q/6 := by cases r <;> cases s <;> simp at * <;> omega
  have n := (ports (p/6) (p%6) (by omega)).2.2.2.1
  rw [k,m.2,(ports (q/6) (q%6) (by omega)).2.2.2.1] at n
  exact ⟨m.1,by omega⟩
def inner (t i r a : Nat) := box (2*t*i+r/3) (r%3+3*a)
theorem innerHook (t i r a : Nat) (hi : i<3*t+2) (hr : r<6*t) (ha : a<2) :
    Hook t (s i r) (inner t i r a) := by
  have p : 0<2*t := by omega
  have m : r/3<2*t := by omega
  have n : 2*t*i+r/3 < ic t := by
    unfold ic
    rw [Nat.mul_comm (3*t+2)]
    have u := Nat.mul_le_mul_left (2*t) hi
    rw [Nat.mul_succ] at u
    omega
  refine ⟨2*t*i+r/3,_,by unfold bc; omega,show r%3+3*a<6 by omega,?_,rfl⟩
  rw [site,if_pos n,Nat.mul_add_div p,Nat.div_eq_of_lt m,Nat.mul_add_mod,Nat.mod_eq_of_lt m]
  simp; omega
theorem casesHook {t : Nat} {v : V} {x : Node} (h : Hook t v x) :
    (∃ i r a, i<3*t+2 ∧ r<6*t ∧ a<2 ∧ v=s i r ∧ x=inner t i r a) ∨
    ∃ rev p, p<12*t+6 ∧ v=point t rev p ∧ x=ri t rev p := by
  obtain ⟨i,a,hi,ha,rfl,rfl⟩ := h
  by_cases m : i<ic t
  · left
    have kt : 0<2*t := by
      by_cases e : t=0
      · simp [ic,e] at m
      · omega
    have k := Nat.mod_lt i kt
    rw [site,if_pos m]
    refine ⟨_,_,a/3,(Nat.div_lt_iff_lt_mul kt).mpr m,?_,by omega,rfl,?_⟩
    · omega
    · unfold inner
      rw [show (3*(i%(2*t))+a%3)/3=i%(2*t) by omega,Nat.div_add_mod]
      congr 1; omega
  · right
    have k := encodeRim t (i-ic t) a (by unfold bc at hi; omega) ha
    rw [site,if_neg m]
    dsimp only at k
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt m)] at k
    exact ⟨_,_,k.1,k.2.2,k.2.1.symm⟩
end Grid
