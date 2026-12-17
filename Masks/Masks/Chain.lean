import Hard
namespace Hard
set_option maxHeartbeats 2000000
abbrev I (n : Nat) := Fin (n+1)
inductive V (n : Nat) where
| c (x : C)
| l (i : I n) (a : A)
| r (i : I n) (a : A)
deriving DecidableEq
open V
variable {n : Nat}
def link (i j : I n) (a b : A) : Prop :=
 (i=j ∧ (a≠0 ∨ b≠0)) ∨ (i.val=j.val+1 ∧ a=0 ∧ b=0)
def E : V n → V n → Prop
| c x,c y => y ∈ row x
| c x,l i a | l i a,c x => x=0 ∧ i=0 ∧ a=0
| c x,r i a | r i a,c x => x=4 ∧ i.val=n ∧ a=0
| l i a,r j b | r j b,l i a => link i j a b
| _,_ => False
theorem flip {x y : V n} (h : E x y) : E y x := by
 cases x <;> cases y <;> simp only [E] at * <;> first | assumption | exact sym _ _ h
theorem simple (x : V n) : ¬E x x := by
 cases x <;> simp only [E,not_false_eq_true]
 exact (rows _).1
theorem one {α : Type} {s : List α} {x y : α} (h : s.length ≤ 1)
    (a : x ∈ s) (b : y ∈ s) : x=y := by
 match s with
 | [] => simp at a
 | [z] => simp at a b; exact a.trans b.symm
 | _::_::_ => simp at h
theorem coreD {x y z w : C} (e : y ∈ row x) (a : z ∈ row x) (b : z ∈ row y)
    (d : w ∈ row x) (f : w ∈ row y) : z=w :=
 one (common x y e) (List.mem_filter.mpr ⟨a,decide_eq_true b⟩)
   (List.mem_filter.mpr ⟨d,decide_eq_true f⟩)
def base : V n → Prop
| c _ => True
| _ => False
theorem tri {x y z : V n} (e : E x y) (a : E x z) (b : E y z) : base x := by
 cases x with
 | c => trivial
 | _ =>
   cases y <;> cases z <;> simp [E,base] at *
   all_goals subst_vars; simp_all [row]
theorem diamond {x y z w : V n} (e : E x y) (a : E x z) (b : E y z)
    (d : E x w) (f : E y w) : z=w := by
 have X := tri e a b
 have Y := tri (flip e) b a
 have Z := tri (flip a) (flip b) e
 have W := tri (flip d) (flip f) e
 cases x <;> cases y <;> cases z <;> cases w <;> simp [base] at *
 exact coreD e a b d f
def Four (x : V n) := ∃ s : List (V n), s.Nodup ∧ s.length=4 ∧ ∀ y, E x y ↔ y ∈ s
theorem regularC (x : C) : Four (n:=n) (c x) := by
 have u : ∀ t : C, ((row t).map (@c n)).Nodup := by
   intro t
   have ht := (rows t).2.1
   generalize row t = s at *
   induction s with
   | nil => simp
   | cons a s ih => simp at ht ⊢; exact ⟨ht.1,ih ht.2⟩
 by_cases p : x=0
 · subst x
   refine ⟨l 0 0 :: (row 0).map c,by simp [u],by simp [row],?_⟩
   intro y; cases y <;> simp [E]
 by_cases q : x=4
 · subst x
   refine ⟨r ⟨n,by omega⟩ 0 :: (row 4).map c,by simp [u],by simp [row],?_⟩
   intro y; cases y <;> simp [E] <;> simp [Fin.ext_iff]
 refine ⟨(row x).map c,u x,by simp [(rows x).2.2,p,q],?_⟩
 intro y; cases y <;> simp [E,p,q]
theorem fourA (x : A) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by revert x; decide
theorem tailA (x : A) : x≠0 ↔ x=1 ∨ x=2 ∨ x=3 := by revert x; decide
theorem regularL (i : I n) (a : A) : Four (l i a) := by
 by_cases p : a=0
 · subst a
   by_cases h : i=0
   · subst i
     refine ⟨[c 0,r 0 1,r 0 2,r 0 3],by simp, rfl,?_⟩
     intro y; cases y <;> simp [E,link,tailA,and_or_left]; rename_i z b; rw [show (0=z) ↔ z=0 from eq_comm]
   · let j : I n := ⟨i.val-1,by omega⟩
     have t (z : I n) : i.val=z.val+1 ↔ z=j := by have hp : i.val ≠ 0 := fun e => h (Fin.ext e); simp [Fin.ext_iff,j]; omega
     refine ⟨[r j 0,r i 1,r i 2,r i 3],by simp, rfl,?_⟩
     intro y; cases y <;> simp [E,link,h,t,tailA,and_or_left]; rename_i z b; rw [show (i=z) ↔ z=i from eq_comm, or_comm]
 · refine ⟨[r i 0,r i 1,r i 2,r i 3],by simp, rfl,?_⟩
   intro y; cases y <;> simp [E,link,p,← and_or_left,fourA] <;> exact eq_comm
theorem regularR (i : I n) (a : A) : Four (r i a) := by
 by_cases p : a=0
 · subst a
   by_cases h : i.val=n
   · have t (z : I n) : z.val≠n+1 := by omega
     refine ⟨[c 4,l i 1,l i 2,l i 3],by simp, rfl,?_⟩
     intro y; cases y <;> simp [E,link,h,t,tailA,and_or_left]
   · let j : I n := ⟨i.val+1,by omega⟩
     have t (z : I n) : z.val=i.val+1 ↔ z=j := by simp [Fin.ext_iff,j]
     refine ⟨[l j 0,l i 1,l i 2,l i 3],by simp, rfl,?_⟩
     intro y; cases y <;> simp [E,link,h,t,tailA,and_or_left] <;> exact or_comm
 · refine ⟨[l i 0,l i 1,l i 2,l i 3],by simp, rfl,?_⟩
   intro y; cases y <;> simp [E,link,p,← and_or_left,fourA]
theorem regular (x : V n) : Four x := by
 cases x with
 | c x => exact regularC x
 | l i a => exact regularL i a
 | r i a => exact regularR i a
theorem connected (S : V n → Prop) (h : S (c 0))
    (step : ∀ x y, E x y → S x → S y) (x : V n) : S x := by
 have left (i : I n) : S (l i 0) := by
   obtain ⟨i,b⟩ := i
   induction i with
   | zero => exact step (c 0) _ ⟨rfl,rfl,rfl⟩ h
   | succ j ih =>
     let t : I n := ⟨j,by omega⟩
     have a : S (r t 1) := step (l t 0) _ (Or.inl ⟨rfl,Or.inr (by decide)⟩) (ih t.isLt)
     have d : S (l t 1) := step (r t 1) _ (Or.inl ⟨rfl,Or.inl (by decide)⟩) a
     have f : S (r t 0) := step (l t 1) _ (Or.inl ⟨rfl,Or.inl (by decide)⟩) d
     exact step (r t 0) _ (Or.inr ⟨rfl,rfl,rfl⟩) f
 have allL (i : I n) (a : A) : S (l i a) := by
   have z : S (r i 1) := step (l i 0) _ (Or.inl ⟨rfl,Or.inr (by decide)⟩) (left i)
   exact step (r i 1) _ (Or.inl ⟨rfl,Or.inr (by decide)⟩) z
 cases x with
 | c v => exact spread (fun u => S (c u)) h (fun u v => step (c u) (c v)) v
 | l i a => exact allL i a
 | r i a => exact step (l i 1) _ (Or.inl ⟨rfl,Or.inl (by decide)⟩) (allL i 1)
def raw : V n → Nat
| c x => x.val
| l i a => 15+8*i.val+a.val
| r i a => 19+8*i.val+a.val
theorem inj (x y : V n) (h : raw x = raw y) : x=y := by
 cases x <;> cases y <;> simp [raw,Fin.ext_iff] at * <;> omega
theorem order (t : Nat) : (∃ x : V n, raw x=t) ↔ t<15+8*(n+1) := by
 constructor
 · rintro ⟨x,rfl⟩; cases x <;> simp [raw] <;> omega
 intro h
 by_cases a : t<15
 · exact ⟨c ⟨t,a⟩,rfl⟩
 let i : I n := ⟨(t-15)/8,by omega⟩
 by_cases b : (t-15)%8<4
 · exact ⟨l i ⟨(t-15)%8,b⟩,by simp [raw,i]; omega⟩
 exact ⟨r i ⟨(t-15)%8-4,by omega⟩,by simp [raw,i]; omega⟩
end Hard
