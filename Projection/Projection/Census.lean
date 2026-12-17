import Transfer
import Audit
namespace Census
open Classical Transfer Width Minimal
variable {V C P : Type}
structure Universe (V : Type) where
 xs : List V
 nd : xs.Nodup
 all : ∀ x, x∈xs
noncomputable def card (u : Universe V) (p : V → Prop) := number u.xs p
variable {u : Universe V} {w : Universe C}
theorem distinct {l : List V} (h : l.Nodup) (i j : Fin l.length) (e : l.get i=l.get j) : i=j := by
 induction l with
 | nil => exact Fin.elim0 i
 | cons a l ih =>
   obtain ⟨n,d⟩ := List.nodup_cons.mp h
   obtain ⟨i,hi⟩ := i
   obtain ⟨j,hj⟩ := j
   cases i <;> cases j
   · rfl
   · rw [List.get_cons_succ] at e
     rename_i j; change a=l.get ⟨j,_⟩ at e
     exact False.elim (n (e.symm ▸ List.get_mem l _ (Nat.lt_of_succ_lt_succ hj)))
   · rw [List.get_cons_succ] at e
     rename_i i; change l.get ⟨i,_⟩=a at e
     exact False.elim (n (e ▸ List.get_mem l _ (Nat.lt_of_succ_lt_succ hi)))
   rw [List.get_cons_succ,List.get_cons_succ] at e
   exact Fin.ext (congrArg Nat.succ (congrArg Fin.val (ih d _ _ e)))
theorem index (u : Universe V) (p : V → Prop) :
 ∃ f : Fin (card u p) → Subtype p, (∀ i j, f i=f j → i=j) ∧ ∀ x, ∃ i, f i=x := by
 let l := u.xs.filter (fun v => decide (p v))
 have d : l.Nodup := List.Nodup.sublist (List.filter_sublist _) u.nd
 have h (i : Fin l.length) : p (l.get i) :=
   of_decide_eq_true (List.mem_filter.mp (List.get_mem l _ i.isLt)).2
 refine ⟨fun i => ⟨l.get i,h i⟩,fun i j e => distinct d i j (congrArg Subtype.val e),?_⟩
 intro x
 obtain ⟨i,e⟩ := List.get_of_mem (show x.val ∈ l from
    List.mem_filter.mpr ⟨u.all _,decide_eq_true x.property⟩)
 exact ⟨i,Subtype.ext e⟩
theorem finLE {m n : Nat} (f : Fin m → Fin n) (h : ∀ i j, f i=f j → i=j) : m≤n := by
 apply Nat.le_of_not_lt;intro lt
 let g : Fin m → Fin m := fun i => ⟨(f i).val,by omega⟩
 have a : ∀ i j, g i=g j → i=j := fun i j e => h _ _ (Fin.ext (congrArg (@Fin.val m) e))
 obtain ⟨i,e⟩ := Audit.onto m g a ⟨n,lt⟩
 have z : (f i).val=n := congrArg Fin.val e
 omega
theorem bound (u : Universe V) (p : V → Prop) (n : Nat) :
 small n p ↔ card u p≤n := by
 obtain ⟨f,h,g⟩ := index u p
 constructor
 · rintro ⟨k,l⟩
   exact finLE (fun i => k (f i)) (fun i j e => h _ _ (l _ _ e))
 intro b
 refine ⟨fun x => ⟨(choose (g x)).val,by omega⟩,?_⟩
 intro x y e
 have t : choose (g x)=choose (g y) := Fin.ext (congrArg (@Fin.val n) e)
 exact (choose_spec (g x)).symm.trans ((congrArg f t).trans (choose_spec (g y)))
theorem embed {p : V → Prop} {q : C → Prop} (u : Universe V) (w : Universe C)
 (h : card u p ≤ card w q) : ∃ f : Subtype p → Subtype q, ∀ i j, f i=f j → i=j := by
 obtain ⟨f,a⟩ := (bound u p _).mpr h
 obtain ⟨g,b,_⟩ := index w q
 exact ⟨fun i => g (f i),fun i j e => a _ _ (b _ _ e)⟩
theorem compare {p : V → Prop} {q : C → Prop} (u : Universe V) (w : Universe C)
 (f : Subtype p → Subtype q) (hi : ∀ i j, f i=f j → i=j) : card u p ≤ card w q := by
 obtain ⟨g,b⟩ := (bound w q _).mpr (Nat.le_refl _)
 exact (bound u p _).mp ⟨fun i => g (f i),fun _ _ e => hi _ _ (b _ _ e)⟩
theorem pos (u : Universe V) (p : V → Prop) : 0<card u p ↔ ∃ x,p x := by
 obtain ⟨f,_,a⟩ := index u p
 constructor
 · intro h;exact ⟨_,(f ⟨0,h⟩).property⟩
 rintro ⟨x,h⟩
 obtain ⟨i,_⟩ := a ⟨x,h⟩
 exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
theorem compl (u : Universe V) (p : V → Prop) :
 card u p + card u (fun v => ¬p v)=u.xs.length := by
 unfold card;generalize u.xs=l
 induction l with
 | nil => rfl
 | cons x l ih =>
   rw [step,step,List.length_cons];by_cases h : p x <;> simp [h] <;> omega
def rows (ys : List C) : List V → List (V × C)
| [] => []
| x::xs => ys.map (Prod.mk x) ++ rows ys xs
theorem member (xs : List V) (ys : List C) (x : V) (y : C) :
 (x,y)∈rows ys xs ↔ x∈xs ∧ y∈ys := by
 induction xs with
 | nil => simp [rows]
 | cons v xs ih =>
   simp [rows,ih,or_and_right,eq_comm (a:=x) (b:=v)]; rw [and_comm (a:=y∈ys) (b:=v=x)]
def grid (u : Universe V) (w : Universe C) : Universe (V × C) where
 xs := rows w.xs u.xs
 all := by rintro ⟨x,y⟩;exact (member _ _ _ _).mpr ⟨u.all _,w.all _⟩
 nd := by
   have h := u.nd
   generalize u.xs=xs at *
   induction xs with
   | nil => simp [rows]
   | cons x xs ih =>
     obtain ⟨a,d⟩ := List.nodup_cons.mp h
     rw [rows];apply List.pairwise_append.mpr
     refine ⟨?_,ih d,?_⟩
     · have n := w.nd
       clear ih; generalize w.xs=ys at *
       induction ys with
       | nil => simp
       | cons y ys i =>
         simp at n ⊢
         exact ⟨fun _ t e => n.1 (e.symm ▸ t),i n.2⟩
     intro p hp q hq e
     obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
     subst q
     exact a ((member _ _ _ _).mp hq).1
def mass (f : V → Nat) : List V → Nat
| [] => 0
| x::xs => f x+mass f xs
theorem pairCount (u : Universe V) (w : Universe C) (R : V × C → Prop) :
 card (grid u w) R=mass (fun x => card w (fun y => R (x,y))) u.xs := by
 change number (rows w.xs u.xs) R=_
 generalize u.xs=xs
 induction xs with
 | nil => rfl
 | cons x xs ih =>
   rw [mass,rows]
   have a (ys : List C) :
    number (ys.map (Prod.mk x) ++ rows w.xs xs) R =
     number ys (fun y => R (x,y)) + number (rows w.xs xs) R := by
     induction ys with
     | nil => simp [number]
     | cons y ys i =>
       rw [List.map_cons,List.cons_append,step,step,i];omega
   rw [a,ih];rfl
theorem empty (u : Universe V) {p : V → Prop} (h : ∀ v, ¬p v) : card u p=0 := by
 exact Nat.eq_zero_of_not_pos (fun e => by obtain ⟨v,t⟩ := (pos u p).mp e;exact h v t)
theorem unique (u : Universe V) {p : V → Prop} (x) (h : p x) (g : ∀ v,p v → v=x) :
 card u p=1 := by
 have l := (pos u p).mpr ⟨x,h⟩
 have a : card u p≤1 := (bound u p 1).mp ⟨fun _ => 0,fun i j _ =>
   Subtype.ext ((g _ i.property).trans (g _ j.property).symm)⟩
 omega
end Census
