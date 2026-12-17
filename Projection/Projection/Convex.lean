import Center
namespace Growth
open Extremal
-- The values may be in scaled integer units. Only inequalities at integer inputs are used.
structure Envelope (b : Nat) (f : Nat → Nat) : Prop where
 zero : f 0=0
 step : ∀ k, 1+f k≤f (k+1)
 convex : ∀ i j d, i≤j → f (i+d)+f j≤f i+f (j+d)
 scale : ∀ k,(b+1)*f k≤f (b*k)
variable {b K M : Nat} {f : Nat → Nat}
theorem collect (e : Envelope b f) (m : Nat) (x : Nat → Nat) (n : Nat)
 (l : ∀ i,i<n → m≤x i) (j : Nat) (h : m≤j) :
 f j+total (fun i => f (x i)) n ≤ n*f m+f (j+total (fun i => x i-m) n) := by
 induction n with
 | zero => simp [total]
 | succ n ih =>
   have a := ih (fun i w => l i (by omega))
   have u := l n (by omega)
   let r := total (fun i => x i-m) n
   have c := e.convex m (j+r) (x n-m) (by omega)
   rw [Nat.add_sub_of_le u] at c
   rw [total,total,Nat.succ_mul]
   dsimp [r] at *
   rw [←Nat.add_assoc j]
   omega
theorem decompose (m : Nat) (x : Nat → Nat) (n : Nat) (l : ∀ i,i<n → m≤x i) :
 total x n=n*m+total (fun i => x i-m) n := by
 induction n with
 | zero => simp [total]
 | succ n ih =>
   have := ih (fun i w => l i (by omega))
   have := l n (by omega)
   rw [total,total,Nat.succ_mul];omega
theorem sumBound (p : 1≤b) (e : Envelope b f) (x : Nat → Nat)
 (l : ∀ i,i<b → x 0≤x (i+1)) :
 total (fun i => f (x i)) (b+1) ≤ f (total (fun i => x (i+1)) b) := by
 let y := fun i => x (i+1)
 have h : x 0≤b*x 0 := by have := Nat.mul_le_mul_right (x 0) p;omega
 have u := collect e (x 0) y b l _ h
 have d := decompose (x 0) y b l
 have s := e.scale (x 0)
 rw [Nat.succ_mul] at s
 rw [shift]
 change f (x 0)+total (fun i => f (y i)) b ≤ f (total y b)
 rw [d]
 omega
theorem domination (p : 1≤b) (e : Envelope b f) {s m} (h : Realizes b K s m) : m≤f s := by
 induction h with
 | empty => omega
 | @grow s x n a _ ih =>
   have z := Nat.le_trans (monotone (f:=n) (g:=fun i => f (x i)) ih) (sumBound p e x a.low)
   rw [a.root,Nat.add_comm 1 (total (fun i => x (i+1)) b)]
   exact Nat.le_trans (Nat.add_le_add_left z 1) (e.step _)
theorem upperScale (p : 1≤b) (e : Envelope b f) (g : OrderMax b K M) :
 M≤1+f (K-1) := by
 obtain ⟨t,w,rfl⟩ := g.2
 obtain ⟨s,q,z⟩ := forward t w.1
 have l := w.2 s q.1
 have m (n : Nat) (c : s≤n) : f s≤f n := by
   induction n with
   | zero => rw [show s=0 by omega];omega
   | succ n ih =>
     by_cases v : s=n+1
     · rw [v];omega
     have := ih (by omega)
     have := e.step n;omega
 exact Nat.add_le_add_left (Nat.le_trans (domination p e z) (m _ (by omega))) _
theorem quadratic (p : 2≤b) (g : OrderMax b K M) : M≤1+(K-1)*(K-1) := by
 apply upperScale (f:=fun n => n*n) (by omega) _ g
 constructor
 · rfl
 · intro i;dsimp only;rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one];omega
 · intro i j d l;dsimp only
   simp only [Nat.add_mul,Nat.mul_add]
   have := Nat.mul_le_mul_left d l
   have := Nat.mul_le_mul_right d l
   omega
 intro i;dsimp only
 have l : b+1≤b*b := by
   have e := Nat.mul_le_mul_left b p
   rw [Nat.mul_two] at e;omega
 have eq : b*i*(b*i)=b*b*(i*i) := by
   rw [Nat.mul_assoc b i,Nat.mul_left_comm i b i,←Nat.mul_assoc b b]
 rw [eq];exact Nat.mul_le_mul_right _ l
end Growth
