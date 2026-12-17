import Center
namespace Growth
open Extremal Host
variable {b t K M : Nat}
def geom (b : Nat) : Nat → Nat
| 0 => 0
| t+1 => 1+b*geom b t
def cap (b t : Nat) := 1+(b+1)*geom b t
def full (b : Nat) : Nat → Host b
| 0 => nil
| t+1 => node (fun _ => full b t)
theorem constSum (x n : Nat) : total (fun _ => x) n=n*x := by
 induction n with
 | zero => simp [total]
 | succ n ih => rw [total,ih,Nat.succ_mul]
theorem order (b t : Nat) : size (full b t)=geom (b+1) t := by
 induction t with
 | zero => rfl
 | succ t ih => rw [full,size,geom,ih,constSum]
theorem closed (p : 1≤b) (t : Nat) : (b-1)*geom b t+1=b^t := by
 induction t with
 | zero => simp [geom]
 | succ t ih =>
   rw [geom,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,Nat.pow_succ,←ih,Nat.add_mul,
      Nat.one_mul,Nat.mul_comm b ((b-1)*geom b t)]
   omega
theorem rise (p : 1≤b) (t : Nat) : geom b t<geom b (t+1) := by
 have := Nat.mul_le_mul_right (geom b t) p
 rw [Nat.one_mul] at this
 rw [geom];omega
theorem stepCap (p : 1≤b) (t : Nat) : cap b t<cap b (t+1) :=
 Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (rise p t) (by omega)) _
theorem depth (p : 1≤b) (t : Nat) : t+1≤cap b t := by
 induction t with
 | zero => simp [cap,geom]
 | succ t ih => have := stepCap p t;omega
theorem fullPeak (p : 1≤b) (t : Nat) : Peak (full b t) (geom b t) ∧
   (∀ K, Fits K (full b (t+1)) ↔ cap b t≤K) := by
 have aux (t : Nat) (K : Nat) (h : Peak (full b t) (geom b t)) :
    Peak (full b (t+1)) (geom b (t+1)) ∧
    (Fits K (full b (t+1)) ↔ Fits K (full b t) ∧ cap b t≤K) := by
   have g := glue (K:=K) (t:=fun _ => full b t) (x:=fun _ => geom b t)
     (s:=geom b (t+1)) (j:=0) (fun _ _ => h) (by omega) (fun _ _ => Nat.le_refl _)
     (by dsimp only;rw [geom,constSum,Nat.succ_mul];omega)
   rw [full]
   refine ⟨g.1,g.2.trans ⟨?_,?_⟩⟩
   · rintro ⟨f,l⟩; refine ⟨f 0 (by omega),?_⟩
     dsimp only at l;rw [geom] at l;unfold cap;rw [Nat.succ_mul];omega
   rintro ⟨f,l⟩;refine ⟨fun _ _ => f,?_⟩
   unfold cap at l;rw [Nat.succ_mul] at l;dsimp only;rw [geom];omega
 induction t with
 | zero =>
   refine ⟨emptyPeak,?_⟩
   intro K
   rw [(aux 0 K emptyPeak).2]
   exact ⟨fun h => h.2,fun h => ⟨(fun _ g => by cases g),h⟩⟩
 | succ t ih =>
   have r := (aux t 0 ih.1).1
   refine ⟨r,?_⟩
   intro K
   rw [(aux _ K r).2,ih.2]
   have := stepCap p t
   omega
theorem lower (p : 1≤b) (g : OrderMax b K M) (l : cap b t≤K) :
 geom (b+1) (t+1)≤M := by
 have f := ((fullPeak p t).2 K).mpr l
 have e := (fullPeak p (t+1)).1
 have m : geom b (t+1)≤K := by unfold cap at l;rw [Nat.succ_mul] at l;rw [geom];omega
 have c : Cut K nil (full b (t+1)) :=
   ⟨(fun _ h => by cases h),f,0,_,emptyPeak,e,by omega⟩
 obtain ⟨v,h,z⟩ := recover _ _ c (by rw [full];simp)
 rw [size,order,Nat.zero_add] at z
 exact z ▸ g.1 v h
theorem scales (p : 2≤b) (k : 1≤K) (g : OrderMax b K M) :
 ∃ t, cap b t≤K ∧ K<cap b (t+1) ∧ geom (b+1) (t+1)≤M ∧
 (b-1)*geom b t+1=b^t ∧ b*geom (b+1) (t+1)+1=(b+1)^(t+1) := by
 obtain ⟨t,l,m⟩ := boundedMax (fun i => cap b i≤K) K ⟨0,by omega,by simp [cap,geom,k]⟩
 refine ⟨t,l,?_,lower (by omega) g l,closed (by omega) t,?_⟩
 · have := depth (b:=b) (by omega) t
   exact Nat.lt_of_not_ge (fun h => Nat.not_succ_le_self t (m _ (by omega) h))
 simpa using closed (b:=b+1) (by omega) (t+1)
end Growth
