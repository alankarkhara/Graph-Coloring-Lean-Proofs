import Chain
namespace Hard
open V
variable {n : Nat}
set_option maxHeartbeats 1500000
abbrev Pins (n : Nat) := V n → Option Hue
def key (x : V n) := match x with
| l i a => if a=1 then (if i=0 then 0 else i.val+1) else n+2+raw x
| r i a => if i=0 ∧ a=1 then 1 else n+2+raw x
| c _ => n+2+raw x
theorem keys (x y : V n) (e : key x = key y) : x=y := by
 cases x <;> cases y <;> simp only [key] at e <;> (repeat' split at e) <;> first
 | exact inj _ _ (Nat.add_left_cancel e)
 | (simp [Fin.ext_iff] at * <;> omega)
def state (d : Nat) (f : Nat → Hue) : Pins n
| c _ => none
| l i a => if a=1 ∧ i.val≤d then some (if i=0 then 0 else f (i.val-1)) else none
| r i a => if i=0 ∧ a=1 then some 1 else none
def domain (p : Pins n) (x : V n) (t : Hue) :=
 (p x = none ∨ p x = some t) ∧ ∀ y, E x y → p y ≠ some t
def U (p : Pins n) (x : V n) := p x=none ∧ ∀ y, E x y → p y=none
theorem allThree (p : Pins n) (x : V n) : U p x ↔ ∀ t, domain p x t := by
 constructor
 · intro h t; exact ⟨Or.inl h.1,fun y e => by simp [h.2 y e]⟩
 intro h
 constructor
 · have a := (h 0).1; have b := (h 1).1
   cases e : p x <;> simp [e] at *; simp_all
 intro y e
 cases a : p y with
 | none => rfl
 | some t => exact False.elim ((h t).2 y e a)
variable (d : Nat) (f : Nat → Hue)
theorem leftNo (i : I n) (a : A) (y : V n) (e : E (l i a) y)
    (p : state d f y ≠ none) : i=0 ∧ y=r 0 1 := by
 cases y <;> simp [E,state,link] at *
 simp_all
theorem rightNo (i : I n) (a : A) (y : V n) (e : E (r i a) y)
    (p : state d f y ≠ none) : i.val≤d ∧ y=l i 1 := by
 cases y <;> simp [E,state,link] at *
 simp_all
theorem safe (x : V n) : ∃ t, domain (state d f) x t := by
 cases x with
 | c v =>
   refine ⟨0,Or.inl rfl,?_⟩
   intro y e; cases y <;> simp [E,state] at * <;> simp_all
 | l i a =>
   refine ⟨if i=0 then 0 else f (i.val-1),by by_cases h : a=1 ∧ i.val≤d <;> simp [state,h] <;> omega,?_⟩
   intro y e h
   obtain ⟨rfl,rfl⟩ := leftNo d f i a y e (by simp [h])
   simp [state] at h
 | r i a =>
   by_cases hi : i=0
   · subst i
     refine ⟨1,by by_cases h : a=1 <;> simp [state,h],?_⟩
     intro y e h
     obtain ⟨_,rfl⟩ := rightNo d f 0 a y e (by simp [h])
     simp [state] at h
   let t : Hue := if f (i.val-1)=0 then 1 else 0
   have diff : f (i.val-1) ≠ t := by dsimp [t]; split <;> simp_all
   refine ⟨t,Or.inl (by simp [state,hi]),?_⟩
   intro y e h
   obtain ⟨b,rfl⟩ := rightNo d f i a y e (by simp [h])
   simp [state,hi,b,diff] at h
theorem win (i : I n) (hi : i.val=d+1) :
    U (state d f) (l i 1) ∧ (∀ y, E (l i 1) y → U (state d f) y) ∧
    ∀ y : V n, U (state d f) y → key (l i 1) ≤ key y := by
 have nz : i≠0 := by simp [Fin.ext_iff,hi]
 refine ⟨⟨by simp [state,hi],?_⟩,?_,?_⟩
 · intro y e
   exact Classical.byContradiction (fun h => nz (leftNo d f i 1 y e h).1)
 · intro y e
   cases y <;> simp [E,link] at e
   obtain ⟨rfl⟩ := e
   refine ⟨by simp [state,nz],?_⟩
   intro z a
   apply Classical.byContradiction
   intro b
   have := (rightNo d f i _ z a b).1
   omega
 · intro y hy
   have t := hy.1
   cases y <;> simp [key,state,nz] at t ⊢ <;> (repeat' split) <;> simp_all [Fin.ext_iff] <;> omega
def put (p : Pins n) (x : V n) (t : Hue) : Pins n := fun y => if y=x then some t else p y
theorem update (i : I n) (hi : i.val=d+1) :
    put (state d f) (l i 1) (f d) = state (d+1) f := by
 funext y
 cases y with
 | c | r => simp [put,state]
 | l j a =>
   by_cases e : j=i
   · subst j
     have nz : i≠0 := by simp [Fin.ext_iff,hi]
     simp [put,state,nz,hi]; split <;> simp_all
   have t : j.val ≤ d+1 ↔ j.val ≤ d := by simp [Fin.ext_iff] at e; omega
   simp [put,state,e,t]
-- Count neighbors with all three colors available in an exhaustive row.
open Classical in
noncomputable def deg (p : Pins n) (s : List (V n)) :=
 (s.filter fun y => decide (U p y)).length
def best (p : Pins n) (x : V n) := U p x ∧ ∀ y, U p y →
 ∀ s t : List (V n), s.length=4 → t.length=4 → (∀ z, E x z ↔ z ∈ s) →
 (∀ z, E y z ↔ z ∈ t) → deg p t < deg p s ∨ (deg p t = deg p s ∧ key x ≤ key y)
open Classical in
theorem winner (i : I n) (hi : i.val=d+1) : best (state d f) (l i 1) := by
 obtain ⟨h,a,b⟩ := win d f i hi
 refine ⟨h,?_⟩
 intro y u s t hs ht es _
 have top : deg (state d f) s = 4 := by
   unfold deg
   rw [List.filter_eq_self.mpr (fun z hz => decide_eq_true (a z ((es z).mpr hz))),hs]
 have le : deg (state d f) t ≤ 4 := by
   rw [←ht]; exact List.length_filter_le _ _
 exact (Nat.lt_or_eq_of_le (Nat.le_trans le (Nat.le_of_eq top.symm))).imp_right (fun e => ⟨e,b y u⟩)
def unsat (n : Nat) := ∀ g : V n → Hue, (∀ x y, E x y → g x ≠ g y) → False
def start (n : Nat) : Pins n := put (put (fun _ => none) (l 0 1) 0) (r 0 1) 1
-- Only the nodes forced before any two-list leaf are needed.
inductive Visit (n : Nat) : Pins n → Prop where
| root : Visit n (start n)
| step {p : Pins n} {x : V n} : Visit n p → unsat n → (∀ y, ∃ t, domain p y t) →
    best p x → (t : Hue) → Visit n (put p x t)
theorem bad (n : Nat) : unsat n :=
 fun g h => impossible (fun x => g (c x)) (fun x y => h (c x) (c y))
theorem reach (b : d ≤ n) : Visit n (state d f) := by
 induction d with
 | zero =>
   have h : state 0 f = start n := by
     funext x
     cases x with
     | c | r => simp [start,state,put]
     | l i a =>
       by_cases e : i=0
       · simp [e,start,state,put]
       have h : 0<i.val := by simp [Fin.ext_iff] at e; omega
       simp [start,state,put,e,h]; omega
   rw [h]; exact .root
 | succ j ih =>
   let i : I n := ⟨j+1,by omega⟩
   rw [← update j f i rfl]
   exact .step (ih (by omega)) (bad n) (safe j f) (winner j f i rfl) _
def digit (m : Nat) : Nat → Hue
| 0 => ⟨m%3,by omega⟩
| j+1 => digit (m/3) j
theorem decode (a b : Nat) (ha : a<3^n) (hb : b<3^n)
    (h : ∀ j, j<n → digit a j = digit b j) : a=b := by
 induction n generalizing a b with
 | zero => simp at ha hb; omega
 | succ j ih =>
   rw [Nat.pow_succ] at ha hb
   have lo := congrArg Fin.val (h 0 (by omega))
   change a%3=b%3 at lo
   have hi := ih (a/3) (b/3) (by omega) (by omega) (fun z hz => h (z+1) (by omega))
   omega
theorem many (n : Nat) : ∃ F : Fin (3^n) → Pins n, (∀ a, Visit n (F a)) ∧
    ∀ a b, F a = F b → a=b := by
 refine ⟨fun a => state n (digit a.val),fun a => reach n _ (Nat.le_refl n),?_⟩
 intro a b e
 apply Fin.ext
 refine decode _ _ a.isLt b.isLt ?_
 intro j hj
 let i : I n := ⟨j+1,by omega⟩
 have nz : i ≠ 0 := by simp [Fin.ext_iff,i]
 have t := congrFun e (l i 1)
 have he : i.val ≤ n := hj
 simpa [state,nz,he,show i.val-1=j from rfl] using t
theorem first (n : Nat) : E (l (0 : I n) 1) (r 0 1) ∧
    key (l (0 : I n) 1)=0 ∧ key (r (0 : I n) 1)=1 := by simp [E,link,key]
theorem exponential (n : Nat) :
    (∀ x y : V n, raw x=raw y → x=y) ∧
    (∀ t, (∃ x : V n, raw x=t) ↔ t<15+8*(n+1)) ∧
    (∀ x : V n, Four x ∧ ¬E x x) ∧
    (∀ x y : V n, E x y → E y x) ∧
    (∀ S : V n → Prop, S (c 0) → (∀ x y, E x y → S x → S y) → ∀ v, S v) ∧
    (∀ x y z w : V n, E x y → E x z → E y z → E x w → E y w → z=w) ∧
    (∀ x y : V n, key x=key y → x=y) ∧
    E (l (0 : I n) 1) (r 0 1) ∧ key (l (0 : I n) 1)=0 ∧ key (r (0 : I n) 1)=1 ∧
    unsat n ∧ ∃ F : Fin (3^n) → Pins n, (∀ a, Visit n (F a)) ∧
    ∀ a b, F a = F b → a=b :=
 ⟨inj,order,fun x => ⟨regular x,simple x⟩,fun _ _ => flip,connected,fun _ _ _ _ => diamond,
 keys,(first n).1,(first n).2.1,(first n).2.2,bad n,many n⟩
end Hard
