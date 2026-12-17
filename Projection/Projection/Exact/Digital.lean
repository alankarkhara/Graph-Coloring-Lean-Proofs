import Std
namespace Digital
def f (n : Nat) : Int :=
 if n=0 then 0 else if n=1 then 1 else
 if n%2=0 then 3*f (n/2) else f (n/2+1)+2*f (n/2)
termination_by n
decreasing_by all_goals omega
theorem z : f 0 = 0 := by rw [f];simp
theorem one : f 1 = 1 := by rw [f];simp
theorem even (a : Nat) : f (2*a) = 3*f a := by
 by_cases e : a=0
 · rw [e];simp [z]
 rw [f,if_neg (by omega),if_neg (by omega),if_pos (by omega),show 2*a/2=a by omega]
theorem odd (a : Nat) : f (2*a+1) = f (a+1)+2*f a := by
 by_cases e : a=0
 · rw [e];simp [z]
 rw [f,if_neg (by omega),if_neg (by omega),if_neg (by omega),show (2*a+1)/2=a by omega]
theorem parity (n : Nat) : (∃ i,n=2*i) ∨ (∃ i,n=2*i+1) := by
 by_cases e : n%2=0
 · exact Or.inl ⟨n/2,by omega⟩
 · exact Or.inr ⟨n/2,by omega⟩

theorem step (a : Nat) : f a ≤ f (a+1) := by
 by_cases k : a=0
 · rw [k,z,show 0+1=1 by omega,one];omega
 rcases parity a with ⟨u,rfl⟩|⟨u,rfl⟩
 · have := step u
   rw [odd,even];omega
 · have := step u
   rw [show 2*u+1+1=2*(u+1) by omega,even,odd];omega
termination_by a
decreasing_by all_goals omega
theorem binary (a b : Nat) (h : b ≤ a) : f a + 2*f b ≤ f (a+b) := by
 by_cases k : b=0
 · rw [k,z];simp
 by_cases eq : a=b
 · rw [eq,show b+b=2*b by omega,even];omega
 rcases parity a with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases parity b with ⟨v,rfl⟩|⟨v,rfl⟩
 · rw [show 2*u+2*v=2*(u+v) by omega,even,even,even]
   have := binary u v (by omega);omega
 · rw [show 2*u+(2*v+1)=2*(u+v)+1 by omega,even,odd,odd]
   have p := binary u v (by omega)
   have r := binary u (v+1) (by omega)
   rw [← Nat.add_assoc] at r;omega
 · rw [show 2*u+1+2*v=2*(u+v)+1 by omega,odd,even,odd]
   have p := binary u v (by omega)
   have r := binary (u+1) v (by omega)
   rw [show u+1+v=u+v+1 by omega] at r;omega
 · rw [show 2*u+1+(2*v+1)=2*(u+v+1) by omega,odd,odd,even]
   have p := binary u (v+1) (by omega)
   have r := binary (u+1) v (by omega)
   rw [← Nat.add_assoc] at p
   rw [show u+1+v=u+v+1 by omega] at r;have g := step u;omega
termination_by a+b
decreasing_by all_goals omega
def tail (k i : Nat) := f (2^k) - f (2^k-i)
theorem te (k i : Nat) (h : i ≤ 2^k) : tail (k+1) (2*i) = 3*tail k i := by
 unfold tail
 rw [show 2^(k+1)=2*2^k by rw [Nat.pow_succ,Nat.mul_comm],
   show 2*2^k-2*i=2*(2^k-i) by omega,even,even];omega
theorem to_ (k i : Nat) (h : i < 2^k) :
 tail (k+1) (2*i+1) = 2*tail k (i+1)+tail k i := by
 unfold tail
 rw [show 2^(k+1)=2*2^k by rw [Nat.pow_succ,Nat.mul_comm],
   show 2*2^k-(2*i+1)=2*(2^k-(i+1))+1 by omega,even,odd,
   show 2^k-(i+1)+1=2^k-i by omega];omega
theorem tm (k i : Nat) (h : i < 2^k) : tail k i ≤ tail k (i+1) := by
 have a := step (2^k-(i+1))
 rw [show 2^k-(i+1)+1=2^k-i by omega] at a
 unfold tail;omega
theorem reverse (k a b : Nat) (h : b ≤ a) (cap : a+b ≤ 2^k) :
 2*tail k (a+b) ≤ 2*tail k a + tail k b := by
 induction k generalizing a b with
 | zero =>
   simp at cap
   rw [show b=0 by omega];simp [tail]
 | succ k ih =>
   rw [Nat.pow_succ] at cap
   by_cases w : b=0
   · rw [w];simp [tail]
   by_cases eq : a=b
   · rw [eq,show b+b=2*b by omega,te k b (by omega)]
     rcases parity b with ⟨v,rfl⟩|⟨v,rfl⟩
     · rw [te k v (by omega)]
       have p := ih v v (by omega) (by omega)
       rw [show v+v=2*v by omega] at p;omega
     · rw [to_ k v (by omega)]
       have p := ih (v+1) v (by omega) (by omega)
       rw [show v+1+v=2*v+1 by omega] at p
       have := tm k v (by omega);omega
   rcases parity a with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases parity b with ⟨v,rfl⟩|⟨v,rfl⟩
   · rw [show 2*u+2*v=2*(u+v) by omega,te k _ (by omega),te k _ (by omega),te k _ (by omega)]
     have := ih u v (by omega) (by omega);omega
   · rw [show 2*u+(2*v+1)=2*(u+v)+1 by omega,to_ k _ (by omega),te k _ (by omega),to_ k _ (by omega)]
     have p := ih u v (by omega) (by omega)
     have r := ih u (v+1) (by omega) (by omega)
     rw [← Nat.add_assoc] at r;omega
   · rw [show 2*u+1+2*v=2*(u+v)+1 by omega,to_ k _ (by omega),to_ k _ (by omega),te k _ (by omega)]
     have p := ih u v (by omega) (by omega)
     have r := ih (u+1) v (by omega) (by omega)
     rw [show u+1+v=u+v+1 by omega] at r;omega
   · rw [show 2*u+1+(2*v+1)=2*(u+v+1) by omega,te k _ (by omega),to_ k _ (by omega),to_ k _ (by omega)]
     have p := ih u (v+1) (by omega) (by omega)
     have r := ih (u+1) v (by omega) (by omega)
     rw [← Nat.add_assoc] at p
     rw [show u+1+v=u+v+1 by omega] at r
     have := tm k u (by omega);omega

theorem shift (k n : Nat) (cap : n ≤ 2^k) :
 f (2^k+n) = f (2^k)+2*f n := by
 induction k generalizing n with
 | zero =>
   simp at cap
   rcases (show n=0 ∨ n=1 by omega) with e|e
   · rw [e];simp [z]
   · rw [e,Nat.pow_zero,show 1+1=2*1 by omega,even];omega
 | succ k ih =>
   rw [Nat.pow_succ] at cap
   rw [show 2^(k+1)=2*2^k by rw [Nat.pow_succ,Nat.mul_comm]]
   rcases parity n with ⟨i,rfl⟩|⟨i,rfl⟩
   · rw [show 2*2^k+2*i=2*(2^k+i) by omega,even,even,even,ih i (by omega)];omega
   · rw [show 2*2^k+(2*i+1)=2*(2^k+i)+1 by omega,odd,even,odd,ih i (by omega),
       Nat.add_assoc,ih (i+1) (by omega)];omega

theorem superAdd (a b : Nat) : f a + f b ≤ f (a+b) := by
 have nonneg (i : Nat) : 0 ≤ f i := by
   induction i with
   | zero => rw [z];omega
   | succ i ih => exact Int.le_trans ih (step i)
 rcases Nat.le_total a b with h|h
 · have p := binary b a h;rw [Nat.add_comm] at p
   have := nonneg a;omega
 · have p := binary a b h;have := nonneg b;omega

theorem maximum (k x y : Nat) (order : x ≤ y) (ratio : y ≤ 2*x)
 (lo : 3*2^k ≤ 2*(x+y)) (hi : x+y ≤ 3*2^k) :
 f x + f y ≤ f (2^k) + f (x+y-2^k) := by
 by_cases l : 2^k ≤ x
 · have e (a : Nat) (u : 2^k ≤ a) (v : a ≤ 2*2^k) :
     f a = f (2^k)+2*f (a-2^k) := by
     have p := shift k (a-2^k) (by omega)
     rwa [show 2^k+(a-2^k)=a by omega] at p
   have h := superAdd (x-2^k) (y-2^k)
   have r := shift k (x-2^k+(y-2^k)) (by omega)
   rw [show 2^k+(x-2^k+(y-2^k))=x+y-2^k by omega] at r
   have := e x l (by omega);have ey := e y (by omega) (by omega);omega
 by_cases u : y ≤ 2^k
 · have h := reverse k (2^k-x) (2^k-y) (by omega) (by omega)
   unfold tail at h
   rw [show 2^k-(2^k-x+(2^k-y))=x+y-2^k by omega,
     show 2^k-(2^k-x)=x by omega,show 2^k-(2^k-y)=y by omega] at h
   have m : f y ≤ f (2^k) := by
     suffices g : ∀ a b : Nat, a ≤ b → f a ≤ f b from g _ _ u
     intro a b p
     induction p with
     | refl => exact Int.le_refl _
     | step _h ih => exact Int.le_trans ih (step _)
   omega
 have ey := shift k (y-2^k) (by omega)
 rw [show 2^k+(y-2^k)=y by omega] at ey
 by_cases small : x+y ≤ 2*2^k
 · have p := binary x (y-2^k) (by omega)
   rw [show x+(y-2^k)=x+y-2^k by omega] at p;omega
 have r := reverse k (2^k-(y-2^k)) (2^k-x) (by omega) (by omega)
 unfold tail at r
 rw [show 2^k-(2^k-(y-2^k)+(2^k-x))=x+y-2*2^k by omega,
     show 2^k-(2^k-(y-2^k))=y-2^k by omega,show 2^k-(2^k-x)=x by omega] at r
 have t := shift k (x+y-2*2^k) (by omega)
 rw [show 2^k+(x+y-2*2^k)=x+y-2^k by omega] at t
 omega
#print axioms binary
#print axioms reverse
#print axioms maximum
end Digital

namespace Digital
-- Normalized branch value is twice order plus one. The smallest branch
-- is repeated, and the two retained sizes are indexed starting from one.
theorem merge (i j : Nat) (h : i ≤ j) (close : j ≤ i+1) :
 2*f i + f j = f (i+j) := by
 rcases (show j=i ∨ j=i+1 by omega) with e|e
 · rw [e,show i+i=2*i by omega,even];omega
 · rw [e,show i+(i+1)=2*i+1 by omega,odd];omega

def feasible (S a b c : Nat) : Prop := 0 < a ∧ a ≤ b ∧ b ≤ c ∧
 a+b+c=S ∧ 2*c ≤ S
def score (a b c : Nat) := 2*f a + f b + f c

theorem central (S k : Nat) (pos : 3 ≤ S) (lo : 3*2^k ≤ 2*S) (hi : S ≤ 3*2^k) :
 (∀ a b c, feasible S a b c → score a b c ≤ f (2^k) + f (S-2^k)) ∧
 (∃ a b c, feasible S a b c ∧ score a b c = f (2^k) + f (S-2^k)) := by
 constructor
 · rintro a b c ⟨_,u,v,w,r⟩
   have p := binary b a u
   rw [Nat.add_comm b a] at p
   have t := maximum k c (a+b) (by omega) (by omega) (by omega) (by omega)
   rw [show c+(a+b)=S by omega] at t
   unfold score;omega
 · let c := min (2^k) (S-2^k)
   let a := (S-c)/2
   let b := S-c-a
   have hc : 2*c ≤ S ∧ S ≤ 3*c := by simp only [c];omega
   have good : feasible S a b c := by
     simp only [feasible,b,a]
     omega
   refine ⟨a,b,c,good,?_⟩
   have m := merge a b good.2.1 (by simp only [b,a];omega)
   unfold score
   rw [m,show a+b=S-c by omega]
   by_cases e : 2^k ≤ S-2^k
   · rw [show c=2^k by simp only [c];omega];omega
   · rw [show c=S-2^k by simp only [c];omega, show S-(S-2^k)=2^k by omega]
#print axioms central
end Digital

namespace Digital
-- A is an arbitrary integer-valued rooted optimum obeying the 4-color recursion.
structure RootOpt (A : Nat → Int) : Prop where
 empty : A 0 = 0
 upper : ∀ i j, i ≤ j → 1 + 2*A i + A j ≤ A (i+j+1)
 attained : ∀ s, 0 < s → ∃ i j, i ≤ j ∧ i+j+1=s ∧ A s=1+2*A i + A j

theorem rootValue (A : Nat → Int) (h : RootOpt A) (s : Nat) :
 2*A s+1=f (s+1) := by
 induction s using Nat.strongRecOn with
 | ind s ih =>
   by_cases z : s=0
   · subst s; rw [h.empty,show 0+1=1 by omega,one];omega
   obtain ⟨i,j,l,w,r⟩ := h.attained s (by omega)
   have m := binary (j+1) (i+1) (by omega)
   rw [show j+1+(i+1)=s+1 by omega] at m
   have e := ih i (by omega)
   have g := ih j (by omega)
   let p := (s-1)/2
   let q := s-1-p
   have d : p ≤ q ∧ q ≤ p+1 ∧ p+q+1=s := by simp only [q,p];omega
   have v := h.upper p q d.1
   rw [d.2.2] at v
   have k := merge (p+1) (q+1) (by omega) (by omega)
   rw [show p+1+(q+1)=s+1 by omega] at k
   have ep := ih p (by omega)
   have eq := ih q (by omega)
   omega

def size (A : Nat → Int) (i j l : Nat) := 1+2*A i + A j + A l
def splitOK (K i j l : Nat) : Prop :=
 i ≤ j ∧ j ≤ l ∧ i+j+l+1=K ∧ 2*l ≤ K

theorem exactFour (A : Nat → Int) (h : RootOpt A) (K k : Nat) (pos : 1 ≤ K)
 (lo : 3*2^k ≤ 2*(K+2)) (hi : K+2 ≤ 3*2^k) :
 (∀ i j l, splitOK K i j l → 2*size A i j l+2 ≤ f (2^k)+f (K+2-2^k)) ∧
 (∃ i j l, splitOK K i j l ∧ 2*size A i j l+2 = f (2^k)+f (K+2-2^k)) := by
 obtain ⟨up,⟨a,b,c,⟨p,u,v,w,r⟩,hit⟩⟩ := central (K+2) k (by omega) lo hi
 have eq (i j l : Nat) : 2*size A i j l+2 = score (i+1) (j+1) (l+1) := by
   unfold size score
   rw [← rootValue A h, ← rootValue A h, ← rootValue A h];omega
 constructor
 · rintro i j l ⟨_,_,_,_⟩
   rw [eq]
   apply up
   unfold feasible;omega
 · refine ⟨a-1,b-1,c-1,?_,?_⟩
   · unfold splitOK;omega
   · rw [eq,show a-1+1=a by omega,show b-1+1=b by omega,show c-1+1=c by omega]
     exact hit
#print axioms rootValue
#print axioms exactFour
end Digital
