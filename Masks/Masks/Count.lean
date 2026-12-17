import MasksFull
import Audit
namespace Count
open Classical
variable {V : Type}
abbrev Mask (V : Type) := V → Bool
noncomputable def put (m : Mask V) (x : V) (b : Bool) : Mask V :=
 fun y => if y = x then b else m y
noncomputable def total : List V → (Mask V → Nat) → Mask V → Nat
 | [],f,m => f m
 | x::l,f,m => total l f (put m x false) + total l f (put m x true)
noncomputable def bit (P : Prop) : Nat := if P then 1 else 0
noncomputable def number (l : List V) (P : Mask V → Prop) :=
 total l (fun m => bit (P m)) (fun _ => false)
theorem lin (l : List V) (f g : Mask V → Nat) (m : Mask V) :
 total l (fun w => f w + g w) m = total l f m + total l g m := by
 induction l generalizing m with
 | nil => rfl
 | cons x l ih => simp only [total,ih];omega
theorem mono (l : List V) (f g : Mask V → Nat) (le : ∀ m, f m ≤ g m) (m : Mask V) :
 total l f m ≤ total l g m := by
 induction l generalizing m with
 | nil => exact le m
 | cons x l ih => exact Nat.add_le_add (ih _) (ih _)
theorem same (l : List V) (full : ∀ v, v ∈ l) (P Q : Mask V → Prop)
 (le : ∀ m, P m → Q m) :
 number l P ≤ number l Q ∧ (number l P = number l Q ↔ ∀ m, Q m → P m) := by
 let f := fun m => bit (P m)
 let g := fun m => bit (Q m)
 have fg (m) : f m ≤ g m := by
   dsimp [f,g,bit];split <;> split <;> first | omega | solve_by_elim
 have step (xs : List V) (m t : Mask V) (out : ∀ v, v ∉ xs → m v = t v)
    (eq : total xs f m = total xs g m) (qt : Q t) : P t := by
   induction xs generalizing m with
   | nil =>
     have e : m = t := funext fun v => out v (by simp)
     subst m; simp [total,f,g,bit,qt] at eq; exact eq
   | cons x xs ih =>
     have a := mono xs f g fg (put m x false)
     have b := mono xs f g fg (put m x true)
     simp only [total] at eq
     apply ih (put m x (t x))
     · intro v nv
       by_cases e : v = x
       · simp [put,e]
       simp [put,e,out v (by simp [nv,e])]
     cases t x <;> omega
 refine ⟨mono l f g fg _,?_,?_⟩
 · exact fun eq t h => step l (fun _ => false) t (fun v n => False.elim (n (full v))) eq h
 intro rev
 have e : P = Q := funext fun m => propext ⟨le m,rev m⟩
 rw [e]
-- A subcube constrains the bits outside F to equal a prescribed mask.
def box (F : V → Prop) (b m : Mask V) := ∀ v, ¬ F v → m v = b v
noncomputable def card (l : List V) (P : V → Prop) := (l.filter (fun v => decide (P v))).length
theorem cube (l : List V) (nd : l.Nodup) (full : ∀ v, v ∈ l) (F : V → Prop) (b : Mask V) :
 number l (box F b) = 2 ^ card l F := by
 let f := fun m => bit (box F b m)
 let ok := fun (xs : List V) (m : Mask V) => ∀ v, v ∉ xs → ¬ F v → m v = b v
 have gen (xs : List V) (h : xs.Nodup) (m : Mask V) :
    total xs f m = if ok xs m then 2 ^ card xs F else 0 := by
   induction xs generalizing m with
   | nil => simp [total,f,bit,ok,box,card]
   | cons x xs ih =>
     obtain ⟨nx,hn⟩ := List.nodup_cons.mp h
     have rule (c : Bool) : ok xs (put m x c) ↔ ok (x::xs) m ∧ (F x ∨ c = b x) := by
       constructor
       · intro t;constructor
         · intro v n nv; simp only [List.mem_cons,not_or] at n
           simpa [put,n.1] using t v n.2 nv
         by_cases d : F x
         · exact Or.inl d
         exact Or.inr (by simpa [put] using t x nx d)
       rintro ⟨r,w⟩ v n nv
       by_cases e : v = x
       · subst v; simp [put,w.resolve_left nv]
       simp [put,e,r v (by simp [e,n]) nv]
     simp only [total,ih hn,rule]
     by_cases o : ok (x::xs) m <;> by_cases a : F x <;> cases e : b x <;>
       simp [o,a,e,card,List.filter_cons,Nat.pow_succ,Nat.mul_two] <;> split <;> simp_all
 unfold number
 exact (gen l nd _).trans (if_pos (fun v n => False.elim (n (full v))))
theorem flags (z0 o0 z1 o1 z2 o2 : Prop)
 (h0 : z0 → ¬ o0) (h1 : z1 → ¬ o1) (h2 : z2 → ¬ o2) :
 bit ((z0 ∧ o1) ∨ (z0 ∧ o2) ∨ (z1 ∧ o0) ∨ (z1 ∧ o2) ∨ (z2 ∧ o0) ∨ (z2 ∧ o1)) + (bit (z0 ∧ o1 ∧ z2) + bit (z1 ∧ o0 ∧ z2) + bit (z0 ∧ o2 ∧ z1) + bit (z0 ∧ o1 ∧ o2) + bit (z1 ∧ o0 ∧ o2) + bit (z2 ∧ o0 ∧ o1)) = bit (z0 ∧ o1) + bit (z0 ∧ o2) + bit (z1 ∧ o0) + bit (z1 ∧ o2) + bit (z2 ∧ o0) + bit (z2 ∧ o1) := by

 by_cases a : z0 <;> by_cases b : o0 <;> by_cases c : z1 <;> by_cases d : o1 <;>
   by_cases e : z2 <;> by_cases f : o2 <;> simp_all [bit]
abbrev Col := Fin 3
def monoBit (p : V → Col) (i : Col) (b : Bool) (m : Mask V) :=
 ∀ v, p v = i → m v = b
def pair (p : V → Col) (i j : Col) (m : Mask V) :=
 monoBit p i false m ∧ monoBit p j true m
def tri (p : V → Col) (i j k : Col) (b : Bool) (m : Mask V) :=
 pair p i j m ∧ monoBit p k b m
def fam (p : V → Col) (m : Mask V) := ∃ i j, i ≠ j ∧ pair p i j m
def D (i j k : Col) := i ≠ j ∧ j ≠ k ∧ i ≠ k
theorem cover : ∀ i j k x : Col, D i j k → x = i ∨ x = j ∨ x = k := by
 unfold D; decide
theorem pf (l : List V) (nd : l.Nodup) (full : ∀ v, v ∈ l) (p : V → Col)
 (i j k : Col) (d : D i j k) :
 number l (pair p i j) = 2 ^ card l (fun v => p v = k) := by
 have e : pair p i j = box (fun v => p v = k) (fun v => decide (p v = j)) := by
   funext m; apply propext
   constructor
   · rintro ⟨a,b⟩ v n
     rcases cover i j k (p v) d with h|h|h
     · simp [h,d.1,a v h]
     · simp [h,b v h]
     exact False.elim (n h)
   intro h
   exact ⟨fun v e => by simpa [e,d.1] using h v (fun k => d.2.2 (e.symm.trans k)),
          fun v e => by simpa [e] using h v (fun k => d.2.1 (e.symm.trans k))⟩
 rw [e];exact cube l nd full _ _
theorem tf (l : List V) (nd : l.Nodup) (full : ∀ v, v ∈ l) (p : V → Col)
 (i j k : Col) (d : D i j k) (b : Bool) :
 number l (tri p i j k b) = 1 := by
 let val := fun v => if p v = i then false else if p v = j then true else b
 have e : tri p i j k b = box (fun _ => False) val := by
   funext m; apply propext
   constructor
   · rintro ⟨⟨a,c⟩,r⟩ v _
     rcases cover i j k (p v) d with h|h|h
     · simp [val,h,a v h]
     · simp [val,h,Ne.symm d.1,c v h]
     simp [val,h,Ne.symm d.2.2,Ne.symm d.2.1,r v h]
   intro h
   exact ⟨⟨fun v e => by simpa [val,e] using h v (by simp),
           fun v e => by simpa [val,e,Ne.symm d.1] using h v (by simp)⟩,
           fun v e => by simpa [val,e,Ne.symm d.2.1,Ne.symm d.2.2] using h v (by simp)⟩
 rw [e,cube l nd full]; have z : card l (fun _ => False) = 0 := by
   have aux (xs : List V) : card xs (fun _ => False) = 0 := by
     induction xs with
     | nil => rfl
     | cons x ys ih => unfold card at *; rw [List.filter_cons,if_neg (by simp)]; exact ih
   exact aux l
 rw [z]
theorem six (p : V → Col) (m : Mask V) : fam p m ↔
 pair p 0 1 m ∨ pair p 0 2 m ∨ pair p 1 0 m ∨ pair p 1 2 m ∨ pair p 2 0 m ∨ pair p 2 1 m := by
 have cases3 : ∀ x : Col, x = 0 ∨ x = 1 ∨ x = 2 := by decide
 constructor
 · rintro ⟨i,j,ne,e⟩
   rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
     first | contradiction | simp [e]
 intro h
 rcases h with h|h|h|h|h|h
 · exact ⟨0,1,by decide,h⟩
 · exact ⟨0,2,by decide,h⟩
 · exact ⟨1,0,by decide,h⟩
 · exact ⟨1,2,by decide,h⟩
 · exact ⟨2,0,by decide,h⟩
 · exact ⟨2,1,by decide,h⟩
noncomputable def pop (l : List V) (p : V → Col) (i : Col) := card l (fun v => p v = i)
theorem partitionCount (l : List V) (nd : l.Nodup) (full : ∀ v, v ∈ l)
 (p : V → Col) (sur : ∀ i, ∃ v, p v = i) :
 number l (fam p) + 6 = 2*(2^pop l p 0 + 2^pop l p 1 + 2^pop l p 2) := by
 have ident : (fun m => bit (fam p m) +
    (bit (tri p 0 1 2 false m) + bit (tri p 1 0 2 false m) + bit (tri p 0 2 1 false m) +
     bit (tri p 0 1 2 true m) + bit (tri p 1 0 2 true m) + bit (tri p 2 0 1 true m))) =
    (fun m => bit (pair p 0 1 m) + bit (pair p 0 2 m) + bit (pair p 1 0 m) +
     bit (pair p 1 2 m) + bit (pair p 2 0 m) + bit (pair p 2 1 m)) := by
   funext m
   have dis (i) : monoBit p i false m → ¬ monoBit p i true m := by
     obtain ⟨v,h⟩ := sur i; intro a b; exact Bool.false_ne_true ((a v h).symm.trans (b v h))
   simp only [six,tri,pair,and_assoc]
   exact flags _ _ _ _ _ _ (dis 0) (dis 1) (dis 2)
 have h := congrArg (fun f => total l f (fun _ => false)) ident
 simp only [lin] at h
 have t := tf l nd full p
 have a := pf l nd full p
 unfold number at t a
 rw [
     t 0 1 2 (by unfold D; decide) false,
     t 1 0 2 (by unfold D; decide) false,
     t 0 2 1 (by unfold D; decide) false,
     t 0 1 2 (by unfold D; decide) true,
     t 1 0 2 (by unfold D; decide) true,
     t 2 0 1 (by unfold D; decide) true,
     a 0 1 2 (by unfold D; decide),
     a 0 2 1 (by unfold D; decide),
     a 1 0 2 (by unfold D; decide),
     a 1 2 0 (by unfold D; decide),
     a 2 0 1 (by unfold D; decide),
     a 2 1 0 (by unfold D; decide)] at h
 unfold number pop; omega
def proper (E : V → V → Prop) (p : V → Col) := ∀ u v, E u v → p u ≠ p v
def success (E : V → V → Prop) (m : Mask V) :=
 ∃ p, proper E p ∧ ∀ v, p v = 2 ∨ p v = (if m v then 1 else 0)
def sameClasses (p r : V → Col) := ∀ x y, p x = p y ↔ r x = r y
theorem enough (E : V → V → Prop) (p : V → Col) (pr : proper E p)
 (m : Mask V) (h : fam p m) : success E m := by
 obtain ⟨i,j,n,a,b⟩ := h
 let tag := fun i j x : Col => if x = i then (0 : Col) else if x = j then 1 else 2
 have inj : ∀ i j x y : Col, i ≠ j → tag i j x = tag i j y → x = y := by
   dsimp only [tag]; decide
 refine ⟨fun v => tag i j (p v),fun u v e eq => pr u v e (inj i j _ _ n eq),?_⟩
 intro v
 by_cases x : p v = i
 · simp [tag,x,a v x]
 by_cases y : p v = j
 · simp [tag,x,y,b v y,Ne.symm n]
 simp [tag,x,y]
theorem unique (l : List V) (full : ∀ v, v ∈ l) (E : V → V → Prop) (p : V → Col)
 (pr : proper E p) (sur : ∀ i, ∃ x, p x = i) :
 number l (fam p) ≤ number l (success E) ∧
 (number l (fam p) = number l (success E) ↔ ∀ r, proper E r → sameClasses r p) := by
 obtain ⟨le,eq⟩ := same l full (fam p) (success E) (enough E p pr)
 refine ⟨le,eq.trans ⟨?_,?_⟩⟩
 · intro sub r hr
   apply Audit.rigidity (by decide) p r sur
   intro M h
   let m := fun v => decide (¬ M v)
   have t (f : V → Col) : fam f m ↔ Audit.member f M := by
     simp [fam,pair,monoBit,Audit.member,m]
   exact (t p).mp (sub m (enough E r hr m ((t r).mpr h)))
 intro un m ok
 obtain ⟨r,hr,h⟩ := ok
 have e := un r hr
 have onto (a : Col) : ∃ v, r v = a := by
   let f := fun i => Classical.choose (sur i)
   have spec (i) : p (f i) = i := Classical.choose_spec (sur i)
   obtain ⟨i,b⟩ := Audit.onto 3 (fun i => r (f i)) (by
     intro i j k; simpa [spec] using (e _ _).mp k) a
   exact ⟨_,b⟩
 obtain ⟨x,hx⟩ := onto 0
 obtain ⟨y,hy⟩ := onto 1
 refine ⟨p x,p y,fun b => (by decide : (0 : Col) ≠ 1) (hx.symm.trans (((e x y).mpr b).trans hy)),?_,?_⟩
 · intro v c
   have d := ((e _ _).mpr c).trans hx
   have t := h v; cases g : m v <;> simp [g,d] at *
 intro v c
 have d := ((e _ _).mpr c).trans hy
 have t := h v; cases g : m v <;> simp [g,d] at *
theorem line (n t : Nat) :
 2^t+n*2^t ≤ 2^n+t*2^t ∧ (2^t+n*2^t = 2^n+t*2^t ↔ n=t ∨ n=t+1) := by
 have pos := Nat.pow_pos (n:=n) (show 0 < 2 by decide)
 rcases Nat.lt_or_ge n t with e|e
 · have h := Nat.mul_le_mul_right (2^t) e
   rw [Nat.succ_mul] at h
   omega
 obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
 rw [Nat.add_mul,Nat.pow_add]
 have gap (k : Nat) : k+1 ≤ 2^k ∧ (k+1 = 2^k → k ≤ 1) := by
   induction k with
   | zero => decide
   | succ k ih => rw [Nat.pow_succ];omega
 have h := Nat.mul_le_mul_right (2^t) (gap k).1
 rw [Nat.succ_mul,Nat.mul_comm (2^k)] at h
 refine ⟨by omega,?_,?_⟩
 · intro w
   have eq : (k+1)*2^t = 2^k*2^t := by rw [Nat.succ_mul,Nat.mul_comm (2^k)];omega
   have := (gap k).2 (Nat.eq_of_mul_eq_mul_right (by exact Nat.pow_pos (by decide)) eq)
   omega
 intro h
 have : k=0 ∨ k=1 := by omega
 rcases this with rfl|rfl <;> simp <;> omega
theorem sizes (l : List V) (p : V → Col) :
 pop l p 0 + pop l p 1 + pop l p 2 = l.length := by
 induction l with
 | nil => rfl
 | cons x xs ih =>
   have cases3 : ∀ x : Col, x = 0 ∨ x = 1 ∨ x = 2 := by decide
   unfold pop card at *
   dsimp only at ih
   rcases cases3 (p x) with h|h|h <;> simp [List.filter_cons,h] <;> omega
def balance (l : List V) (p : V → Col) :=
 ∀ i j, pop l p i ≤ pop l p j + 1
theorem optimum (l : List V) (p : V → Col) (t r : Nat) (eq : l.length = 3*t+r) (lt : r < 3) :
 let s := 2^pop l p 0 + 2^pop l p 1 + 2^pop l p 2
 let target := (3-r)*2^t + r*2^(t+1)
 target ≤ s ∧ (target = s ↔ balance l p) := by
 have e := sizes l p
 have a := line (pop l p 0) t
 have b := line (pop l p 1) t
 have c := line (pop l p 2) t
 have m := congrArg (fun n => n * 2^t) (e.trans eq)
 dsimp only at m
 simp only [Nat.add_mul,Nat.mul_assoc] at m
 have u : (3-r)*2^t + r*2^(t+1) = 3*2^t + r*2^t := by
   rw [Nat.pow_succ,← Nat.mul_assoc]
   have h := congrArg (fun n => n * 2^t) (show 3-r+r = 3 by omega)
   dsimp only at h; rw [Nat.add_mul] at h; omega
 dsimp only; rw [u]
 refine ⟨by omega,?_,?_⟩
 · intro hit i j
   have h (x : Col) : pop l p x = t ∨ pop l p x = t+1 := by
     have cases3 : ∀ z : Col, z = 0 ∨ z = 1 ∨ z = 2 := by decide
     rcases cases3 x with rfl|rfl|rfl <;> omega
   have := h i; have := h j; omega
 intro good
 have := good 0 1; have := good 1 0
 have := good 0 2; have := good 2 0
 have := good 1 2; have := good 2 1
 omega
theorem counting (l : List V) (nd : l.Nodup) (full : ∀ v, v ∈ l)
 (E : V → V → Prop) (col : ∃ p, proper E p) (three : ∀ p, proper E p → ∀ i, ∃ v, p v = i)
 (t r : Nat) (eq : l.length = 3*t+r) (lt : r < 3) :
 let lower := 2*((3-r)*2^t + r*2^(t+1))-6
 lower ≤ number l (success E) ∧
 (lower = number l (success E) ↔
    ∃ p, proper E p ∧ balance l p ∧ ∀ u, proper E u → sameClasses u p) := by
 dsimp only
 have facts (p) (pr : proper E p) :
    2*((3-r)*2^t + r*2^(t+1)) ≤ number l (success E)+6 ∧
    (2*((3-r)*2^t + r*2^(t+1)) = number l (success E)+6 ↔
      balance l p ∧ ∀ u, proper E u → sameClasses u p) := by
   have f := partitionCount l nd full p (three p pr)
   obtain ⟨a,b⟩ := unique l full E p pr (three p pr)
   obtain ⟨c,d⟩ := optimum l p t r eq lt
   rw [← b,← d];omega
 have h : 3 ≤ (3-r)*2^t + r*2^(t+1) := by
   have a := Nat.mul_le_mul_left (3-r) (show 1 ≤ 2^t from Nat.pow_pos (by decide))
   have b := Nat.mul_le_mul_left r (show 1 ≤ 2^(t+1) from Nat.pow_pos (by decide))
   omega
 obtain ⟨p,pr⟩ := col
 have aux := facts p pr
 refine ⟨by omega,?_,?_⟩
 · intro hit; exact ⟨p,pr,aux.2.mp (by omega)⟩
 rintro ⟨u,q,b⟩
 have := (facts u q).2.mpr b
 omega
#print axioms partitionCount
#print axioms counting
def enc (i : Col) : MasksFull.C :=
 if i = 0 then some false else if i = 1 then some true else none
def dec : MasksFull.C → Col
 | none => 2
 | some false => 0
 | some true => 1
theorem bridge (E : V → V → Prop) (m : Mask V) :
 success E m ↔ MasksFull.Accept E m := by
 have left : ∀ a, dec (enc a) = a := by decide
 have right : ∀ a, enc (dec a) = a := by
   rintro (_|(_|_)) <;> rfl
 constructor
 · rintro ⟨p,pr,h⟩
   refine ⟨fun v => enc (p v),fun u v e z => pr u v e (by simpa only [left] using congrArg dec z),?_⟩
   intro v
   rcases h v with a|a
   · left; dsimp only;rw [a]; rfl
   right; dsimp only;rw [a]; cases m v <;> rfl
 rintro ⟨p,pr,h⟩
 refine ⟨fun v => dec (p v),fun u v e z => pr u v e (by simpa only [right] using congrArg enc z),?_⟩
 intro v
 rcases h v with a|a
 · left; dsimp only;rw [a];rfl
 right; dsimp only;rw [a];cases m v <;> rfl
theorem sharp (l : List V) (nd : l.Nodup) (full : ∀ v, v ∈ l)
 (p : V → Col) (sur : ∀ i, ∃ v, p v = i) (bal : balance l p)
 (t r : Nat) (eq : l.length = 3*t+r) (lt : r < 3) :
 number l (success (fun x y => p x ≠ p y)) = 2*((3-r)*2^t+r*2^(t+1))-6 := by
 let E := fun x y => p x ≠ p y
 have pr : proper E p := fun _ _ e => e
 have rigid (u) (h : proper E u) :
   (∀ i, ∃ v, u v = i) ∧ sameClasses u p := by
   let f := fun i => Classical.choose (sur i)
   have spec (i) : p (f i) = i := Classical.choose_spec (sur i)
   have back (x y) (w : u x = u y) : p x = p y :=
     Classical.byContradiction fun n => h x y n w
   have onto := Audit.onto 3 (fun i => u (f i)) (fun i j e => by simpa [spec] using back _ _ e)
   have form (x) : u (f (p x)) = u x := by
     obtain ⟨i,hi⟩ := onto (u x)
     have e : i = p x := (spec i).symm.trans (back _ _ hi)
     rw [← e];exact hi
   exact ⟨fun i => by obtain ⟨j,w⟩ := onto i; exact ⟨_,w⟩,
     fun x y => ⟨back x y,fun e => (form x).symm.trans
       ((congrArg (fun i => u (f i)) e).trans (form y))⟩⟩
 exact ((counting l nd full E ⟨p,pr⟩ (fun u h => (rigid u h).1) t r eq lt).2.mpr
   ⟨p,pr,bal,fun u h => (rigid u h).2⟩).symm
#print axioms bridge
#print axioms sharp
end Count
