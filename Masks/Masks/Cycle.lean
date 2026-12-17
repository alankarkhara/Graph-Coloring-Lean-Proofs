import Count
import Palette
namespace Cycle
open Classical Count
def sum (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => sum f n + f n
theorem congrSum {f g : Nat → Nat} (e : ∀ i, f i = g i) (n : Nat) : sum f n = sum g n :=
 congrArg (fun h => sum h n) (funext e)
theorem shift (f : Nat → Nat) (n : Nat) (period : ∀ i, f (i+n) = f i)
 (k : Nat) : sum (fun i => f (k+i)) n = sum f n := by
 have tel (k t : Nat) :
   sum (fun i => f (k+1+i)) t + f k = sum (fun i => f (k+i)) t + f (k+t) := by
   induction t with
   | zero => simp [sum]
   | succ t ih =>
     rw [sum,sum,show k+1+t=k+(t+1) by omega]; omega
 induction k with
 | zero => simp
 | succ k ih => have h := tel k n; rw [period] at h; omega
theorem triples (f : Nat → Nat) (t k : Nat) (h : ∀ j, f (k+3*j) + f (k+3*j+1) + f (k+3*j+2) = 4) :
 sum (fun i => f (k+i)) (3*t) = 4*t := by
 induction t with
 | zero => simp [sum]
 | succ t ih =>
   rw [show 3*t.succ=3*t+3 by omega,sum,sum,sum]
   have a := h t
   simp only [← Nat.add_assoc] at *
   omega
def cut (a b : Bool) : Nat := if a = b then 0 else 1
def point (m : Nat → Bool) (i : Nat) := cut (m i) (m (i+1)) + cut (m i) (m (i+2))
theorem localBound : ∀ a b c : Bool,
 2*(cut a b+cut a c)+cut b c ≤ 3+cut a b ∧
 (2*(cut a b+cut a c)+cut b c = 3+cut a b ↔ c ≠ a) := by decide
theorem bound (m : Nat → Bool) (n : Nat) :
 2*sum (point m) n + cut (m n) (m (n+1)) ≤ 3*n+cut (m 0) (m 1) ∧
 (2*sum (point m) n + cut (m n) (m (n+1)) = 3*n+cut (m 0) (m 1) ↔
    ∀ i, i < n → m (i+2) ≠ m i) := by
 induction n with
 | zero => simp [sum]
 | succ n ih =>
   have h := localBound (m n) (m (n+1)) (m (n+2))
   rw [sum]; unfold point at *
   simp only [Nat.succ_eq_add_one,show n+1+1=n+2 from rfl] 
   refine ⟨by omega,?_,?_⟩
   · intro e i lt
     by_cases t : i = n
     · subst i;exact h.2.mp (by omega)
     exact ih.2.mp (by omega) i (by omega)
   intro all
   have := h.2.mpr (all n (by omega))
   have := ih.2.mpr (fun i b => all i (by omega))
   omega
variable {n : Nat} (hn : 0 < n)
def pos (i : Nat) : Fin n := ⟨i%n,Nat.mod_lt _ hn⟩
def verts := (List.range n).map (pos hn)
theorem full (v : Fin n) : v ∈ verts hn :=
 List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,Fin.ext (Nat.mod_eq_of_lt v.isLt)⟩
theorem nodup : (verts hn).Nodup := by
 have aux (xs : List Nat) (nd : xs.Nodup) (small : ∀ i, i ∈ xs → i < n) :
    (xs.map (pos hn)).Nodup := by
   induction xs with
   | nil => simp
   | cons x xs ih =>
     obtain ⟨a,b⟩ := List.nodup_cons.mp nd
     refine List.nodup_cons.mpr ⟨?_,ih b (fun _ h => small _ (by simp [h]))⟩
     intro h
     obtain ⟨y,m,e⟩ := List.mem_map.mp h
     have d := congrArg Fin.val e
     dsimp [pos] at d
     rw [Nat.mod_eq_of_lt (small y (by simp [m])),Nat.mod_eq_of_lt (small x (by simp))] at d
     exact a (d ▸ m)
 exact aux _ (List.nodup_range _) (fun i h => List.mem_range.mp h)
theorem period (i) : pos hn (i+n) = pos hn i := Fin.ext (Nat.add_mod_right i n)
def graph (a b : Fin n) := ∃ i j, (j=i+1 ∨ j=i+2) ∧
 ((pos hn i = a ∧ pos hn j = b) ∨ (pos hn i = b ∧ pos hn j = a))
def score (m : Mask (Fin n)) := sum (point (fun i => m (pos hn i))) n
theorem cuts (m : Mask (Fin n)) : 2*score hn m ≤ 3*n ∧
 (2*score hn m = 3*n ↔ ∀ i, m (pos hn (i+2)) ≠ m (pos hn i)) := by
 have h := bound (fun i => m (pos hn i)) n
 rw [show pos hn n=pos hn 0 by simpa using period hn 0,show n+1=1+n by omega,period] at h
 unfold score
 refine ⟨by omega,?_,?_⟩
 · intro e i
   have t := h.2.mp (by omega) (i%n) (Nat.mod_lt _ hn)
   have s : pos hn (i%n+2) = pos hn (i+2) := Fin.ext (Nat.mod_add_mod i n 2)
   simpa only [s,show pos hn (i%n)=pos hn i from Fin.ext (Nat.mod_mod i n)] using t
 intro all
 have := h.2.mpr (fun i _ => all i)
 omega
def res (v : Fin n) : Col := ⟨v.val%3,by omega⟩
variable (mul : 3 ∣ n)
include mul in
theorem mod3 (i : Nat) : res (pos hn i) = (⟨i%3,by omega⟩ : Col) :=
 Fin.ext (Nat.mod_mod_of_dvd i mul)
include mul in
theorem pc : proper (graph hn) res := by
 rintro x y ⟨i,j,t,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ eq <;>
   rw [mod3 hn mul,mod3 hn mul] at eq <;>
   have := congrArg Fin.val eq <;> dsimp only at this <;> omega
include hn mul in
theorem sur : ∀ i : Col, ∃ v : Fin n, res v = i :=
 fun i => ⟨pos hn i.val,by rw [mod3 hn mul];exact Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
theorem repeat3 (f : Fin n → Col) (pr : proper (graph hn) f) (i : Nat) :
 f (pos hn i) = f (pos hn (i+3)) :=
 Palette.periodic (fun i => f (pos hn i))
  (fun j => pr _ _ ⟨j,_,.inl rfl,.inl ⟨rfl,rfl⟩⟩)
  (fun j => pr _ _ ⟨j,_,.inr rfl,.inl ⟨rfl,rfl⟩⟩) i
theorem reduced (f : Fin n → Col) (pr : proper (graph hn) f) (i : Nat) :
 f (pos hn i) = f (pos hn (i%3)) := by
 induction i using Nat.strongRecOn with
 | ind i ih =>
   by_cases a : i < 3
   · rw [Nat.mod_eq_of_lt a]
   have e := repeat3 hn f pr (i-3)
   rw [Nat.sub_add_cancel (by omega : 3 ≤ i)] at e
   rw [← e,ih (i-3) (by omega),show (i-3)%3=i%3 by omega]
theorem rigid (f : Fin n → Col) (pr : proper (graph hn) f) :
 sameClasses f res := by
 have back (x : Fin n) : f x = f (pos hn (res x).val) := by
   have h := reduced hn f pr x.val
   rw [show pos hn x.val=x from Fin.ext (Nat.mod_eq_of_lt x.isLt)] at h
   exact h
 intro x y
 rw [back x,back y]
 constructor
 · intro e
   apply Fin.ext;apply Classical.byContradiction; intro ne
   have u := (res x).isLt;have v := (res y).isLt
   apply pr _ _ _ e
   by_cases a : (res x).val < (res y).val
   · exact ⟨(res x).val,(res y).val,by omega,.inl ⟨rfl,rfl⟩⟩
   exact ⟨(res y).val,(res x).val,by omega,.inr ⟨rfl,rfl⟩⟩
 intro e;rw [e]
theorem group3 (g : Nat → Nat) (t : Nat) (h : ∀ j, g (3*j)+g (3*j+1)+g (3*j+2)=1) :
 sum g (3*t)=t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   rw [show 3*t.succ=3*t+3 by omega,sum,sum,sum]
   have := h t;omega
theorem tally (P : Fin n → Prop) :
 card (verts hn) P = sum (fun i => bit (P (pos hn i))) n := by
 have aux (k : Nat) : card ((List.range k).map (pos hn)) P =
     sum (fun i => bit (P (pos hn i))) k := by
   induction k with
   | zero => rfl
   | succ k ih =>
     rw [sum,← ih,List.range_succ];unfold card
     by_cases a : P (pos hn k) <;> simp [List.filter_append,a,bit]
 exact aux n
theorem equalClass (f : Fin n → Col) (pr : proper (graph hn) f) (a : Col)
 (t : Nat) (eq : n = 3*t) : pop (verts hn) f a = t := by
 unfold pop; rw [tally]
 have local3 : ∀ i j k a : Col, i ≠ j → j ≠ k → i ≠ k →
     bit (i=a)+bit (j=a)+bit (k=a)=1 := by
   intro i j k a u v w
   rcases cover i j k a ⟨u,v,w⟩ with rfl|rfl|rfl <;> simp [bit,u,v,w,Ne.symm u,Ne.symm v,Ne.symm w]
 let g := fun i => bit (f (pos hn i) = a)
 have all (j) : g (3*j)+g (3*j+1)+g (3*j+2)=1 :=
   local3 _ _ _ _ (pr _ _ ⟨3*j,_,.inl rfl,.inl ⟨rfl,rfl⟩⟩)
    (pr _ _ ⟨3*j+1,_,.inl rfl,.inl ⟨rfl,rfl⟩⟩)
    (pr _ _ ⟨3*j,_,.inr rfl,.inl ⟨rfl,rfl⟩⟩)
 exact (congrArg (sum g) eq).trans (group3 g t all)
include mul in
theorem successCount (t : Nat) (eq : n = 3*t) :
 number (verts hn) (success (graph hn)) = 6*2^t-6 := by
 have p := pc hn mul
 have s := sur hn mul
 have same := (unique (verts hn) (full hn) (graph hn) res p s).2.mpr (rigid hn)
 have c := partitionCount _ (nodup hn) (full hn) _ s
 rw [same,equalClass hn _ p 0 t eq,equalClass hn _ p 1 t eq,equalClass hn _ p 2 t eq] at c
 omega
theorem localSuccess : ∀ a b c : Bool, a ≠ b →
 (cut a b + cut a c) + (cut b c + cut b a) + (cut c a + cut c b) = 4 := by decide
include mul in
theorem successScore (t : Nat) (eq : n = 3*t) (m : Mask (Fin n))
 (ok : success (graph hn) m) : score hn m = 4*t := by
 have p := pc hn mul
 have s := sur hn mul
 have e := (unique (verts hn) (full hn) (graph hn) res p s).2.mpr (rigid hn)
 obtain ⟨i,j,ne,lo,hi⟩ := (same _ (full hn) _ _ (enough _ _ p)).2.mp e m ok
 let g := fun x => m (pos hn x)
 have per (x) : g (x+n) = g x := by simp [g,period]
 have periodic (x) : point g (x+n) = point g x := by
   unfold point;rw [per,show x+n+1=x+1+n by omega,show x+n+2=x+2+n by omega,per,per]
 have orient (k : Nat) (a b : Bool) (diff : a ≠ b)
     (first : ∀ r, g (k+3*r) = a) (second : ∀ r, g (k+3*r+1) = b) :
     score hn m = 4*t := by
   have h (r) : point g (k+3*r) + point g (k+3*r+1) + point g (k+3*r+2) = 4 := by
     let x := k+3*r
     have u : g (x+3) = a := by rw [show x+3=k+3*(r+1) by dsimp [x];omega];exact first _
     have v : g (x+4) = b := by rw [show x+4=k+3*(r+1)+1 by dsimp [x];omega];exact second _
     change (cut (g x) (g (x+1)) + cut (g x) (g (x+2))) +
       (cut (g (x+1)) (g (x+2)) + cut (g (x+1)) (g (x+3))) +
       (cut (g (x+2)) (g (x+3)) + cut (g (x+2)) (g (x+4))) = 4
     rw [show g x=a from first r,show g (x+1)=b from second r,u,v]
     exact localSuccess a b _ diff
   exact (shift _ n periodic k).symm.trans
      ((congrArg (sum (fun i => point g (k+i))) eq).trans (triples _ t k h))
 have ord : (i.val+1)%3=j.val ∨ (j.val+1)%3=i.val := by
   have n' : i.val ≠ j.val := fun e => ne (Fin.ext e)
   omega
 rcases ord with h|h
 · apply orient i.val false true (by decide)
   · intro r; apply lo; rw [mod3 hn mul];apply Fin.ext;dsimp;omega
   intro r; apply hi;rw [mod3 hn mul];apply Fin.ext;dsimp;omega
 apply orient j.val true false (by decide)
 · intro r;apply hi;rw [mod3 hn mul];apply Fin.ext;dsimp;omega
 intro r;apply lo;rw [mod3 hn mul];apply Fin.ext;dsimp;omega
def Maximal (m : Mask (Fin n)) := ∀ u, score hn u ≤ score hn m
theorem maxScore (four : 4 ∣ n) (m : Mask (Fin n)) (high : Maximal hn m) :
 2*score hn m = 3*n := by
 let w := fun v : Fin n => decide (v.val%4 < 2)
 have hit : 2*score hn w = 3*n := by
   apply (cuts hn w).2.mpr
   intro i; simp only [w,pos,Nat.mod_mod_of_dvd _ four]
   by_cases x : i%4 < 2
   · simp [x,show ¬(i+2)%4 < 2 by omega]
   simp [x,show (i+2)%4 < 2 by omega]
 have := high w
 have := (cuts hn m).1
 omega
theorem sumPlus (a b c : Nat → Nat) (h : ∀ i, a i+b i=c i) (k : Nat) :
 sum a k + sum b k = sum c k := by
 induction k with
 | zero => rfl
 | succ k ih => rw [sum,sum,sum,← h];omega
theorem each (m : Mask (Fin n)) (hi : 2*score hn m = 3*n)
 (f : Fin n → Col) (pr : proper (graph hn) f) (t : Nat) (eq : n = 3*t)
 (a : Col) (b : Bool) :
 2*card (verts hn) (fun v => m v = b ∧ f v = a) = t := by
 let g := fun i => bit (m (pos hn i) = b ∧ f (pos hn i) = a)
 have per (i) : g (i+n) = g i := by simp [g,period]
 have flip (i) : m (pos hn (6+i)) ≠ m (pos hn i) := by
   have u := (cuts hn m).2.mp hi
   have h := u i
   have k := u (i+2)
   have p := u (i+4)
   rw [show 6+i=i+4+2 by omega]
   have q : m (pos hn (i+4)) = m (pos hn i) := by
     rw [show i+4=i+2+2 by omega]
     exact (show ∀ x y z : Bool, y ≠ x → z ≠ y → z = x by decide) _ _ _ h k
   rw [q] at p;exact p
 have all (i) : g i + g (6+i) = bit (f (pos hn i)=a) := by
   have e : f (pos hn (6+i)) = f (pos hn i) := by
     rw [show 6+i=i+3+3 by omega,← repeat3 hn f pr (i+3),← repeat3 hn f pr i]
   dsimp only [g]; rw [e]
   have r := flip i
   by_cases u : f (pos hn i) = a
   · simp [u,bit]
     cases h : m (pos hn i) <;> cases k : m (pos hn (6+i)) <;> cases b <;> simp_all
   simp [u,bit]
 have r := sumPlus _ _ _ all n
 rw [shift g n per 6] at r
 have size := equalClass hn f pr a t eq
 unfold pop at size
 rw [tally] at size
 rw [tally,Nat.two_mul]
 exact r.trans size
include mul in
theorem maxRepair (m : Mask (Fin n)) (hi : 2*score hn m = 3*n)
 (t : Nat) (eq : n=3*t) : MasksFull.Repair (verts hn) (graph hn) m t := by
 have p := pc hn mul
 have good (f : Fin n → Col) (pr : proper (graph hn) f) :
    MasksFull.Proper (graph hn) (fun v => enc (f v)) := by
   have left : ∀ a, dec (enc a) = a := by decide
   exact fun u v e h => pr _ _ e (by simpa only [left] using congrArg dec h)
 obtain ⟨r,rep,_,_,z⟩ := MasksFull.radius (verts hn) (graph hn) m ⟨_,good _ p⟩
 have e : 3*r=(verts hn).length := by
   apply z.mpr
   intro f pr b
   have right : ∀ a, enc (dec a) = a := by rintro (_|(_|_)) <;> rfl
   have legal : proper (graph hn) (fun v => dec (f v)) :=
     fun x y e h => pr _ _ e (by simpa only [right] using congrArg enc h)
   have val (a : MasksFull.C) : 2*MasksFull.cnt (verts hn) m f b a = t := by
     have h := each hn m hi _ legal t eq (dec a) b
     unfold card at h
     dsimp only at h
     simp only [show ∀ x y, dec x = dec y ↔ x=y from fun x y => ⟨fun e => by simpa only [right] using congrArg enc e,fun e => congrArg dec e⟩] at h
     exact h
   have := val MasksFull.R;have := val MasksFull.G;have := val MasksFull.B
   constructor <;> omega
 simp only [verts,List.length_map,List.length_range] at e
 rwa [show t=r by omega]
theorem squared (q : Nat) (h : n=12*q) :
 (∀ m, Maximal hn m → score hn m = 3*n/2 ∧ MasksFull.Repair (verts hn) (graph hn) m (n/3)) ∧
 (∀ m, success (graph hn) m → score hn m = 4*n/3) ∧
 number (verts hn) (success (graph hn)) = 6*2^(n/3)-6 := by
 have three : 3 ∣ n := ⟨4*q,by omega⟩
 have eq : n=3*(n/3) := by omega
 refine ⟨?_,?_,successCount hn three _ eq⟩
 · intro m hi
   have hit := maxScore hn ⟨3*q,by omega⟩ m hi
   exact ⟨by omega,maxRepair hn three m hit _ eq⟩
 intro m ok
 have := successScore hn three _ eq m ok
 omega
#print axioms squared
end Cycle
