import Convex
import Growth
namespace Power
open Extremal Growth
variable {b K M : Nat}
-- Integer piecewise linear interpolation with knots at powers of b.
def grid (b : Nat) : Nat → Nat → Nat
 | 0,x => b*x-1
 | t+1,x => b*grid b t x + b*(b+1)^t*(x-b^(t+1))
theorem origin (b t : Nat) : grid b t 0=0 := by
 induction t with
 | zero => simp [grid]
 | succ t ih => simp [grid,ih]
theorem unit (p : 2≤b) (t : Nat) : grid b t 1=b^t*(b-1) := by
 induction t with
 | zero => simp [grid]
 | succ t ih =>
   have z : 1≤b^(t+1) := Nat.pow_pos (by omega)
   rw [grid,Nat.sub_eq_zero_of_le z,Nat.mul_zero,Nat.add_zero,ih,Nat.pow_succ',Nat.mul_assoc]
theorem convex (b t i j d : Nat) (l : i≤j) :
 grid b t (i+d)+grid b t j≤grid b t i+grid b t (j+d) := by
 induction t with
 | zero =>
   simp only [grid,Nat.mul_add]
   have := Nat.mul_le_mul_left b l;omega
 | succ t ih =>
   have h := Nat.mul_le_mul_left b ih
   have r := Nat.mul_le_mul_left (b*(b+1)^t)
     (show i+d-b^(t+1)+(j-b^(t+1))≤i-b^(t+1)+(j+d-b^(t+1)) by omega)
   rw [Nat.mul_add,Nat.mul_add] at h r
   simp only [grid];omega
theorem add (b t i j : Nat) : grid b t i+grid b t j≤grid b t (i+j) := by
 have z := convex b t 0 i j (Nat.zero_le _)
 rw [origin,Nat.zero_add,Nat.zero_add] at z;omega
theorem mono (b t : Nat) {x y : Nat} (l : x≤y) : grid b t x≤grid b t y := by
 have z := add b t x (y-x);rw [Nat.add_sub_of_le l] at z;omega
theorem dilate (p : 2≤b) (t x : Nat) :
 grid b (t+1) (b*x)=b*(b+1)*grid b t x := by
 induction t with
 | zero =>
   cases x with
   | zero => simp [origin]
   | succ x =>
     have z : b*(x+1)-1=b*x+(b-1) := by rw [Nat.mul_succ];omega
     have r : b*(b*(x+1))-1=b*(b*(x+1)-1)+(b-1) := by
       rw [Nat.mul_sub_left_distrib];have := Nat.mul_le_mul_left b (show 1≤b*(x+1) by rw [Nat.mul_succ];omega)
       rw [Nat.mul_one] at *;omega
     rw [grid,grid,grid,r,Nat.pow_one,Nat.pow_zero,Nat.mul_one, Nat.mul_add,
         Nat.mul_assoc b (b+1),Nat.succ_mul]
     have g : b*(x+1)-b=b*x := by rw [Nat.mul_succ];omega
     rw [g,z];simp only [Nat.mul_add];omega
 | succ t ih =>
   rw [grid,ih,grid, @Nat.pow_succ' b (t+1),←Nat.mul_sub_left_distrib, @Nat.pow_succ' (b+1) t, Nat.mul_add (b*(b+1))]
   congr 1 <;> ac_rfl
theorem scale (p : 2≤b) (t x : Nat) (l : x≤b^t) :
 (b+1)*grid b t x≤grid b t (b*x) := by
 have z := dilate p t x
 have g := Nat.mul_le_mul_left b l
 rw [grid,@Nat.pow_succ' b t,Nat.sub_eq_zero_of_le g,Nat.mul_zero,Nat.add_zero,Nat.mul_assoc] at z
 exact Nat.le_of_mul_le_mul_left (Nat.le_of_eq z.symm) (by omega)
theorem knot (p : 2≤b) (t : Nat) : grid b t (b^t)=grid b t 1*(b+1)^t := by
 induction t with
 | zero => simp
 | succ t ih =>
   rw [@Nat.pow_succ' b t,dilate p,ih,unit p,unit p,@Nat.pow_succ' b t,@Nat.pow_succ' (b+1) t]
   ac_rfl
theorem gather (b t : Nat) (m : Nat) (x : Nat → Nat) (n : Nat)
 (l : ∀ i,i<n → m≤x i) (j : Nat) (h : m≤j) :
 (grid b t) j+total (fun i => (grid b t) (x i)) n ≤ n*(grid b t) m+(grid b t) (j+total (fun i => x i-m) n) := by
 induction n with
 | zero => simp [total]
 | succ n ih =>
   have a := ih (fun i w => l i (by omega))
   have u := l n (by omega)
   let r := total (fun i => x i-m) n
   have c := convex b t m (j+r) (x n-m) (by omega)
   rw [Nat.add_sub_of_le u] at c
   rw [total,total,Nat.succ_mul]
   dsimp [r] at *
   rw [←Nat.add_assoc j]
   omega
theorem combine (p : 2≤b) (t : Nat) (x : Nat → Nat)
 (l : ∀ i,i<b → x 0≤x (i+1)) (a : total (fun i => x (i+1)) b≤b^t) :
 total (fun i => grid b t (x i)) (b+1) ≤ grid b t (total (fun i => x (i+1)) b) := by
 let y := fun i => x (i+1)
 have h : x 0≤b*x 0 := by have := Nat.mul_le_mul_right (x 0) p;omega
 have u := gather b t (x 0) y b l _ h
 have d := decompose (x 0) y b l
 change total y b≤_ at a
 have s := scale p t (x 0) (by omega)
 rw [Nat.succ_mul] at s
 rw [shift]
 change grid b t (x 0)+total (fun i => grid b t (y i)) b ≤ grid b t (total y b)
 rw [d];omega
theorem times (r : Nat) (x : Nat → Nat) (n : Nat) :
 total (fun i => r*x i) n=r*total x n := by
 induction n with
 | zero => simp [total]
 | succ n ih => rw [total,ih,total,Nat.mul_add]
theorem tensor (p : 2≤b) (t r : Nat) {s m} (h : Realizes b K s m)
 (l : r*s≤b^t) : grid b t r*m≤grid b t (r*s) := by
 induction h with
 | empty => simp
 | @grow s x n a _ ih =>
   have d (i) (e : i<b+1) := ih i e (Nat.le_trans
     (Nat.mul_le_mul_left r (Nat.le_of_lt (smaller (by omega) a i e))) l)
   rw [a.root,Nat.mul_add,Nat.mul_one] at l ⊢
   have z := combine p t (fun i => r*x i) (fun i e => Nat.mul_le_mul_left r (a.low i e))
     (by rw [times];omega)
   rw [times] at z
   have j := monotone (f:=fun i => grid b t r*n i) (g:=fun i => grid b t (r*x i)) d
   rw [times] at j
   rw [Nat.mul_add,Nat.mul_one]
   exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans j z) _) (add _ _ _ _)

-- Comparison against all rational exponents t/d.
def Under (b x y : Nat) := ∀ d t : Nat, x^d≤b^t → y^d≤(b+1)^t
theorem sharp (p : 2≤b) (g : OrderMax b K M) : Under b (K-1) (M-1) := by
 obtain ⟨t,w,rfl⟩ := g.2
 obtain ⟨s,q,z⟩ := forward t w.1
 have l := w.2 s q.1
 rw [Nat.add_sub_cancel_left]
 intro d j h
 have aux (a : Nat) (le : s^a≤b^j) : grid b j 1*(size t)^a ≤ grid b j (s^a) := by
   induction a with
   | zero => simp
   | succ a ih =>
     have v : s^a≤b^j := by
       by_cases r : s=0
       · exact Nat.le_trans (Nat.pow_le_pow_left (show s≤1 by omega) a) (by simp;exact Nat.pow_pos (by omega))
       exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)) le
     rw [Nat.pow_succ] at le
     rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc]
     exact Nat.le_trans (Nat.mul_le_mul_right _ (ih v)) (tensor p j _ z le)
 have e := Nat.le_trans (Nat.pow_le_pow_left (show s≤K-1 by omega) d) h
 have a := Nat.le_trans (aux d e) (mono b j e)
 rw [knot p] at a
 apply Nat.le_of_mul_le_mul_left a
 rw [unit p];exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)

theorem binary {s m} (h : Realizes 1 K s m) : m+1≤2^s := by
 induction h with
 | empty => decide
 | @grow s x n a _ ih =>
   have g := a.root
   have l := a.low 0 (by decide)
   simp [total] at g l ⊢
   have p := ih 0 (by decide)
   have z := ih 1 (by decide)
   have := Nat.pow_le_pow_right (by decide : 0<2) l
   rw [g,Nat.add_comm 1 (x 1), Nat.pow_succ];omega

theorem three (k : 1≤K) (m : OrderMax 1 K M) :
 2^((K-1)/2)≤M ∧ M+2≤3*2^(K/2) := by
 constructor
 · let t := (K-1)/2
   have eq (j : Nat) : geom 1 j=j := by
     induction j with
     | zero => rfl
     | succ j ih => rw [geom,ih,Nat.one_mul,Nat.add_comm]
   have h : cap 1 t≤K := by unfold cap;rw [eq];dsimp [t];omega
   have g := lower (by decide) m h
   have c := closed (b:=2) (by decide) (t+1)
   rw [Nat.pow_succ] at c
   change geom 2 (t+1)≤M at g
   change 1*geom 2 (t+1)+1=2^t*2 at c
   have : 1≤2^t := Nat.pow_pos (by decide)
   change 2^t≤M
   omega
 obtain ⟨A,o⟩ := optExists (b:=1) (by decide)
 obtain ⟨x,l,e⟩ := centerHit (by decide) k o m
 have h (i) (g : i<3) : A (x i)+1≤2^(K/2) := by
   obtain ⟨t,p,a⟩ := (o (x i)).1
   have fit : Fits (2*x i+1) t := fun _ u => by have := centerCap (by decide) p u;omega
   obtain ⟨s,j,y⟩ := forward t fit
   have r := uniquePeak j p
   rw [←a];exact Nat.le_trans (binary y) (Nat.pow_le_pow_right (by decide) (r.symm ▸ l.1.1 i g))
 have i := h 0 (by decide)
 have j := h 1 (by decide)
 have a := h 2 (by decide)
 simp [value,total] at e;omega

def Band (b X Y D : Nat) :=
 ∃ j : Nat,b^j≤X ∧ X<b^(j+1) ∧ (b+1)^j≤D*Y ∧ Y≤D*(b+1)^j

theorem interval (p : 2≤b) (X : Nat) (x : 1≤X) :
 ∃ j : Nat,b^j≤X ∧ X<b^(j+1) := by
 have lt (n : Nat) : n<b^n := by
   induction n with
   | zero => simp
   | succ n ih =>
     have t := Nat.mul_le_mul_left (b^n) p
     rw [Nat.pow_succ];omega
 obtain ⟨j,a,m⟩ := boundedMax (fun i => b^i≤X) X ⟨0,Nat.zero_le _,by simpa using x⟩
 refine ⟨j,a,?_⟩
 apply Nat.lt_of_not_ge;intro h
 have := lt (j+1)
 exact Nat.not_succ_le_self j (m (j+1) (by omega) h)
theorem capBound (p : 2≤b) (t : Nat) : cap b t≤b^(t+2) := by
 have h := closed (b:=b) (by omega) t
 have l := Nat.mul_le_mul_right (geom b t) (show 1≤b-1 by omega)
 rw [Nat.one_mul] at l
 have k := Nat.mul_le_mul_left b p
 have v : b+1≤b^2 := by rw [Nat.pow_succ,Nat.pow_one];omega
 have g := Nat.mul_le_mul v (show 1+geom b t≤b^t by omega)
 rw [Nat.mul_add,Nat.mul_one] at g
 unfold cap;rw [Nat.pow_add,Nat.mul_comm (b^t) (b^2)];omega
theorem lowerBand (p : 2≤b) (k : 1≤K) (m : OrderMax b K M) :
 ∃ t : Nat,K≤b^(t+3) ∧ (b+1)^t≤M := by
 obtain ⟨t,_,h,a,_,z⟩ := scales p k m
 refine ⟨t,Nat.le_trans (Nat.le_of_lt h) (capBound p (t+1)),?_⟩
 rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_comm ((b+1)^t)] at z
 have g : 1≤(b+1)^t := Nat.pow_pos (by omega)
 apply Nat.le_of_mul_le_mul_left _ (show 0<b by omega)
 have := Nat.mul_le_mul_left b a;omega
theorem band (p : 2≤b) (k : 1≤K) (m : OrderMax b K M) : Band b K M ((b+1)^3) := by
 obtain ⟨j,g,h⟩ := interval p K k
 obtain ⟨t,l,a⟩ := lowerBand p k m
 refine ⟨j,g,h,?_,?_⟩
 · have r : j≤t+3 := Nat.le_of_not_gt (fun o => Nat.not_lt_of_ge (Nat.le_trans g l) (Nat.pow_lt_pow_of_lt p o))
   have z := Nat.pow_le_pow_right (show 0<b+1 by omega) r
   rw [Nat.pow_add,Nat.mul_comm] at z
   exact Nat.le_trans z (Nat.mul_le_mul_left _ a)
 have z := sharp p m 1 (j+1) (by rw [Nat.pow_one];omega)
 rw [Nat.pow_one,Nat.pow_succ,Nat.mul_comm] at z
 have a : b+1+1≤(b+1)^3 := by
   have v := Nat.pow_le_pow_right (show 0<b+1 by omega) (by decide : 2≤3)
   have y := Nat.mul_le_mul_left (b+1) p
   rw [Nat.pow_succ (b+1) 1,Nat.pow_one] at v
   rw [Nat.mul_succ (b+1) b] at v;omega
 have e := Nat.mul_le_mul_right ((b+1)^j) a
 rw [Nat.succ_mul] at e
 have : 1≤(b+1)^j := Nat.pow_pos (by omega)
 omega
end Power
