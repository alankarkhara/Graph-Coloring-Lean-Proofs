import Cubic
namespace Expansion
open Classical
-- k counts vertices minus one. d counts twice the number of edges.
-- p counts vertices reserved against the disjoint packing budget.
inductive Piece (q : Nat) : Nat → Nat → Nat → Prop where
 | bridge : Piece q 1 2 0
 | cycle (k) : 2 ≤ k → Piece q k (2*(k+1)) (if q = 3 then k+1 else 0)
 | small (k) : k+1 < q → Piece q k ((k+1)*k) 0
 | full : Piece q (q-1) (q*(q-1)) q

inductive Ledger (q : Nat) : Nat → Nat → Nat → Prop where
 | nil : Ledger q 0 0 0
 | add {k d p a b c} : Ledger q k d p → Piece q a b c →
    Ledger q (k+a) (d+b) (p+c)

variable {q k d p : Nat}

theorem charge (hq : 3 ≤ q) (s : Piece q k d p) :
 q*d ≤ q*((q-1)*k) + (q-1)*p := by
 cases s with
 | bridge => simpa using Nat.mul_le_mul_left q (show 2 ≤ q-1 by omega)
 | cycle k hk =>
   by_cases eq : q = 3
   · subst q;simp;omega
   have a := Nat.mul_le_mul_right k (show 3 ≤ q-1 by omega)
   exact Nat.le_trans (Nat.mul_le_mul_left q (show 2*(k+1) ≤ (q-1)*k by omega))
     (Nat.le_add_right _ _)
 | small k h =>
   simpa using Nat.mul_le_mul_left q (Nat.mul_le_mul_right k (show k+1 ≤ q-1 by omega))
 | full =>
   have a : q*(q-1) = (q-1)*(q-1) + (q-1) := by
     calc
       _ = (q-1+1)*(q-1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
       _ = _ := by rw [Nat.add_mul,Nat.one_mul]
   rw [a,Nat.mul_add,Nat.mul_comm q (q-1)];exact Nat.le_refl _

theorem sumCharge (hq : 3 ≤ q) (s : Ledger q k d p) :
 q*d ≤ q*((q-1)*k) + (q-1)*p := by
 induction s with
 | nil => simp
 | add _ piece ih =>
   have a := charge hq piece
   simp only [Nat.mul_add]
   omega

theorem strictExpansion {v b w : Nat} (hq : 3 ≤ q) (s : Ledger q k d p)
 (rank : k+1 ≤ v) (packing : p ≤ v) (degree : q*v = d+b) (capacity : b ≤ q*w) :
 (q*q+1)*v < (q*q)*(v+w) := by
 have a := sumCharge hq s
 have c := Nat.mul_le_mul_left (q-1) packing
 have e := congrArg (fun i => q*i) degree
 have f := Nat.mul_le_mul_left q capacity
 have slack : q*((q-1)*k) + q*(q-1) ≤ q*((q-1)*v) := by
   rw [← Nat.mul_add,← Nat.mul_succ];exact Nat.mul_le_mul_left q (Nat.mul_le_mul_left _ rank)
 have positive : 0 < q*(q-1) := Nat.mul_pos (by omega) (by omega)
 have u (i : Nat) : (q-1)*i + i = q*i := by
   rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ q)]
 have l : q*((q-1)*v) + q*v = q*(q*v) := by rw [← Nat.mul_add,u]
 change q*(q*v) = q*(d+b) at e
 rw [Nat.mul_add] at e
 have := u v
 rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc]
 omega

-- Power comparison avoids rounding or real arithmetic.
def Radius (q n R : Nat) := n*(q*q)^R ≤ (q*q+1)^R

theorem iterate {B : Nat} (pos : 0 < B) (v : Nat → Nat) (base : 1 ≤ v 0)
 (r : Nat) (step : ∀ i, i < r → (B+1)*v i < B*v (i+1)) :
 (B+1)^r + (if r = 0 then 0 else 1) ≤ B^r*v r := by
 induction r with
 | zero => simpa
 | succ r ih =>
   have a := ih (fun i h => step i (by omega))
   have b := Nat.mul_le_mul_right (B+1) (show (B+1)^r ≤ B^r*v r by omega)
   have c := Nat.mul_lt_mul_of_pos_left (step r (by omega)) (Nat.pow_pos (n:=r) pos)
   rw [Nat.pow_succ,Nat.pow_succ,if_neg (Nat.succ_ne_zero _)]
   rw [Nat.mul_assoc,Nat.mul_comm (v r)] at b
   rw [Nat.mul_assoc]
   omega

theorem radiusLarge {n R : Nat} (hq : 3 ≤ q) (hn : q < n) (hr : Radius q n R) : q ≤ R := by
 let B := q*q
 have pos : 0 < B := Nat.mul_pos (by omega) (by omega)
 have low : 2*q ≤ B := Nat.mul_le_mul_right _ (by omega)
 have bound (i) (hi : i ≤ q) : B*(B+1)^i ≤ (B+2*i)*B^i := by
   induction i with
   | zero => simp
   | succ i ih =>
     have a := Nat.mul_le_mul_right (B+1) (ih (by omega))
     have b : (B+2*i)*(B+1) ≤ (B+2*(i+1))*B := by
       rw [Nat.mul_succ,show B+2*(i+1) = B+2*i+2 by omega,Nat.add_mul (B+2*i)]
       omega
     rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc]
     apply Nat.le_trans a
     rw [Nat.mul_assoc,Nat.mul_comm (B^i),← Nat.mul_assoc,Nat.mul_comm (B^i),← Nat.mul_assoc]
     exact Nat.mul_le_mul_right _ b
 apply byContradiction; intro no
 have h := Nat.le_trans (Nat.mul_le_mul_left B hr) (bound R (by omega))
 rw [← Nat.mul_assoc,Nat.mul_comm _ (B^R),Nat.mul_comm (B+2*R)] at h
 have c := Nat.le_of_mul_le_mul_left h (Nat.pow_pos pos)
 have d := Nat.mul_le_mul_left B (show 3 ≤ n by omega)
 omega

variable {V : Type}
def total (f : V → Nat) : List V → Nat
 | [] => 0
 | x::xs => f x + total f xs

theorem addTotal (vs : List V) (f g : V → Nat) :
 total (fun i => f i + g i) vs = total f vs + total g vs := by
 induction vs with
 | nil => rfl
 | cons => simp only [total];omega

theorem scale (vs : List V) (f : V → Nat) :
 total (fun i => q*f i) vs = q*total f vs := by
 induction vs with
 | nil => simp [total]
 | cons _ _ ih => simp only [total,ih,Nat.mul_add]

theorem compare (vs : List V) {f g : V → Nat} (h : ∀ x, f x ≤ g x) :
 total f vs ≤ total g vs := by
 induction vs with
 | nil => exact Nat.le_refl _
 | cons x _ ih => exact Nat.add_le_add (h x) ih

theorem transpose (vs us : List V) (f : V → V → Nat) :
 total (fun i => total (f i) us) vs = total (fun j => total (fun i => f i j) vs) us := by
 induction vs with
 | nil =>
   change 0 = total (fun _ => 0) us
   induction us <;> simp only [total,Nat.zero_add] <;> first | assumption | rfl
 | cons x xs ih =>
   simp only [total,ih,addTotal]

noncomputable def mark (P : V → Prop) (i : V) : Nat := if P i then 1 else 0
noncomputable def count (vs : List V) (P : V → Prop) := total (mark P) vs
noncomputable def arcs (vs : List V) (E : V → V → Prop) (P Q : V → Prop) :=
 total (fun i => total (fun j => mark (fun z => P i ∧ E i z ∧ Q z) j) vs) vs

theorem splitEdges (vs : List V) (E : V → V → Prop)
 (deg : ∀ i, count vs (E i) = q) (P : V → Prop) :
 q*count vs P = arcs vs E P P + arcs vs E P (fun v => ¬ P v) := by
 unfold count arcs
 rw [← scale,← addTotal]
 congr 1
 funext i
 rw [← addTotal]
 by_cases a : P i
 · rw [show mark P i = 1 by simp [mark,a],Nat.mul_one,← deg i]
   unfold count
   congr 1;funext j
   by_cases b : P j <;> simp [mark,a,b]
 simp [mark,a]
 generalize vs = us
 induction us <;> simp only [total,Nat.zero_add] <;> first | assumption | rfl

theorem capacity (vs : List V) (E : V → V → Prop) (sym : ∀ i j, E i j → E j i)
 (deg : ∀ i, count vs (E i) = q) (P : V → Prop) :
 arcs vs E P (fun v => ¬ P v) ≤ q*count vs (fun v => ¬ P v ∧ ∃ u, P u ∧ E u v) := by
 unfold arcs count
 rw [transpose,← scale]
 apply compare
 intro j
 rw [← deg j,Nat.mul_comm]
 unfold count; rw [← scale]
 apply compare
 intro i
 by_cases a : P i ∧ E i j ∧ ¬ P j
 · have b : ∃ u, P u ∧ E u j := ⟨i,a.1,a.2.1⟩
   simp [mark,a.1,a.2.1,a.2.2,sym _ _ a.2.1,b]
 exact Nat.le_trans (show mark (fun z => P i ∧ E i z ∧ ¬ P z) j ≤ 0 by exact Nat.le_of_eq (if_neg a)) (Nat.zero_le _)

def ball (E : V → V → Prop) (root : V) : Nat → V → Prop
 | 0 => fun v => v = root
 | r+1 => fun v => ball E root r v ∨ ∃ u, ball E root r u ∧ E u v

theorem layer (vs : List V) (E : V → V → Prop) (x : V) (r : Nat) :
 count vs (ball E x (r+1)) = count vs (ball E x r) +
   count vs (fun v => ¬ ball E x r v ∧ ∃ u, ball E x r u ∧ E u v) := by
 unfold count;rw [← addTotal]
 congr 1;funext i
 by_cases a : ball E x r i <;> simp [mark,ball,a]

theorem countBound (vs : List V) (P : V → Prop) : count vs P ≤ vs.length := by
 unfold count
 induction vs with
 | nil => exact Nat.le_refl _
 | cons i _ ih =>
   simp only [total,List.length_cons]
   have : mark P i ≤ 1 := by unfold mark;split <;> omega
   omega

theorem contains {vs : List V} {x : V} (m : x ∈ vs) (P : V → Prop) (p : P x) :
 1 ≤ count vs P := by
 unfold count
 induction vs with
 | nil => simp at m
 | cons i l ih =>
   rw [total]
   rcases List.mem_cons.mp m with rfl|a
   · simp [mark,p]
   have := ih a
   omega

def Accounted (vs : List V) (E : V → V → Prop) (q : Nat) (P : V → Prop) :=
 ∃ k p, Ledger q k (arcs vs E P P) p ∧ k+1 ≤ count vs P ∧ p ≤ count vs P

theorem grow (vs : List V) (E : V → V → Prop) (sym : ∀ i j, E i j → E j i)
 (deg : ∀ i, count vs (E i) = q) (x : V) (hq : 3 ≤ q) (r : Nat)
 (s : Accounted vs E q (ball E x r)) :
 (q*q+1)*count vs (ball E x r) < (q*q)*count vs (ball E x (r+1)) := by
 obtain ⟨_,_,a,b,c⟩ := s
 rw [layer]
 exact strictExpansion hq a b c (splitEdges vs E deg _) (capacity vs E sym deg _)

theorem escapes {R : Nat} (vs : List V) (E : V → V → Prop)
 (sym : ∀ i j, E i j → E j i) (loop : ∀ i, ¬ E i i)
 (deg : ∀ i, count vs (E i) = q) (x : V) (mem : x ∈ vs)
 (hq : 3 ≤ q) (hr : Radius q vs.length R) :
 ∃ r, r < R ∧ ¬ Accounted vs E q (ball E x r) := by
 have hn : q < vs.length := by
   rw [← deg x]
   have aux {l : List V} (m : x ∈ l) : count l (E x) < l.length := by
     induction l with
     | nil => simp at m
     | cons u l ih =>
       change mark (E x) u + count l (E x) < l.length+1
       have b := countBound l (E x)
       rcases List.mem_cons.mp m with rfl|a
       · simp [mark,loop];omega
       have := ih a
       unfold mark;split <;> omega
   exact aux mem
 have qr := radiusLarge hq hn hr
 apply byContradiction;intro no
 have step (r) (lt : r < R) := grow vs E sym deg x hq r
   (byContradiction (fun a => no ⟨r,lt,a⟩))
 have a := iterate (B:=q*q) (Nat.mul_pos (by omega) (by omega))
   (fun i => count vs (ball E x i)) (contains mem _ (by simp [ball])) R step
 rw [if_neg (by omega : R ≠ 0)] at a
 have b := Nat.mul_le_mul_left ((q*q)^R) (countBound vs (ball E x R))
 unfold Radius at hr
 rw [Nat.mul_comm vs.length] at hr
 dsimp only at a
 omega

-- For each piece record the tree children, internal degrees and the vertices
-- belonging to full cliques (also cycles when q=3).
structure Part (V : Type) where
 child : V → Nat
 degree : V → Nat
 packed : V → Nat

def Fits (vs : List V) (q : Nat) (a : Part V) :=
 Piece q (total a.child vs) (total a.degree vs) (total a.packed vs) ∧
 ∀ x, (q-1)*a.packed x ≤ a.degree x

def column (ps : List (Part V)) (f : Part V → V → Nat) (x : V) :=
 total (fun a => f a x) ps

theorem columns {ps : List (Part V)} {vs : List V} (ok : ∀ a ∈ ps, Fits vs q a) :
 Ledger q (total (column ps Part.child) vs) (total (column ps Part.degree) vs)
   (total (column ps Part.packed) vs) := by
 induction ps with
 | nil =>
   have a (f : Part V → V → Nat) : total (column [] f) vs = 0 := by
     clear ok
     induction vs with
     | nil => rfl
     | cons _ _ ih => exact (Nat.zero_add _).trans ih
   rw [a,a,a];exact .nil
 | cons a ps ih =>
   have b (f : Part V → V → Nat) :
       total (column (a::ps) f) vs = total (column ps f) vs + total (f a) vs := by
     rw [Nat.add_comm,← addTotal];rfl
   rw [b,b,b]
   exact .add (ih (fun i m => ok i (List.mem_cons_of_mem _ m))) (ok a (by simp)).1

theorem packing {ps : List (Part V)} {vs : List V} (ok : ∀ a ∈ ps, Fits vs q a)
 (hq : 3 ≤ q) (x : V) (cap : column ps Part.degree x ≤ q) :
 column ps Part.packed x ≤ 1 := by
 have b : (q-1)*column ps Part.packed x ≤ column ps Part.degree x := by
   clear cap
   induction ps with
   | nil => simp [column,total]
   | cons a ps ih =>
     have m := (ok a (by simp)).2 x
     have n := ih (fun i t => ok i (List.mem_cons_of_mem _ t))
     change (q-1)*(a.packed x + column ps Part.packed x) ≤ a.degree x + column ps Part.degree x
     rw [Nat.mul_add];exact Nat.add_le_add m n
 apply byContradiction;intro no
 have := Nat.mul_le_mul_left (q-1) (show 2 ≤ column ps Part.packed x by omega)
 omega

noncomputable def inside (vs : List V) (E : V → V → Prop) (P : V → Prop) (i : V) :=
 count vs (fun z => P i ∧ E i z ∧ P z)

def Decomposed (vs : List V) (E : V → V → Prop) (q : Nat) (x : V) (P : V → Prop) :=
 ∃ ps : List (Part V), (∀ a ∈ ps, Fits vs q a) ∧
 (∀ i, column ps Part.degree i = inside vs E P i) ∧
 (∀ i, column ps Part.child i + mark (fun j => j = x) i ≤ mark P i)

theorem account {vs : List V} {E : V → V → Prop} {x : V} {P : V → Prop}
 (mem : x ∈ vs) (hq : 3 ≤ q) (deg : ∀ i, count vs (E i) = q)
 (s : Decomposed vs E q x P) : Accounted vs E q P := by
 obtain ⟨ps,ok,eq,b⟩ := s
 have a := columns ok
 rw [funext eq] at a
 refine ⟨_,_,a,?_,?_⟩
 · have c := compare vs b
   rw [addTotal] at c
   exact Nat.le_trans (Nat.add_le_add_left (contains mem (fun j => j = x) rfl) _) c
 apply compare
 intro i
 have le : inside vs E P i ≤ count vs (E i) := by
   apply compare
   intro j
   by_cases e : E i j
   · simp [mark,e];split <;> omega
   simp [mark,e]
 have cap := packing ok hq i (by rw [eq,← deg i];exact le)
 by_cases pi : P i
 · simpa [mark,pi] using cap
 have zero : inside vs E P i = 0 := by
   unfold inside count
   simp [mark,pi]
   clear a ok mem eq le deg
   induction vs with
   | nil => rfl
   | cons _ _ ih => simp [total,mark,ih]
 have each (a : Part V) (m : a ∈ ps) : a.packed i ≤ a.degree i := by
   have h := (ok a m).2 i
   have := Nat.mul_le_mul_right (a.packed i) (show 1 ≤ q-1 by omega)
   omega
 have bound : column ps Part.packed i ≤ column ps Part.degree i := by
   clear a ok b eq cap
   induction ps with
   | nil => exact Nat.le_refl _
   | cons u l ih =>
     exact Nat.add_le_add (each u (by simp)) (ih (fun a m => each a (List.mem_cons_of_mem _ m)))
 rw [eq,zero] at bound
 exact Nat.le_trans bound (Nat.zero_le _)

theorem smallSafe {R : Nat} (vs : List V) (E : V → V → Prop)
 (sym : ∀ i j, E i j → E j i) (loop : ∀ i, ¬ E i i)
 (deg : ∀ i, count vs (E i) = q) (x : V) (mem : x ∈ vs)
 (hq : 3 ≤ q) (hr : Radius q vs.length R)
 (localStep : ∀ r, r < R → Decomposed vs E q x (ball E x r) ∨
   ∃ S, Cubic.Safe E q S ∧ S.length ≤ max (4*r+2) (2*q)) :
 ∃ S, Cubic.Safe E q S ∧ S.length ≤ 4*R+2 := by
 obtain ⟨r,lt,no⟩ := escapes vs E sym loop deg x mem hq hr
 obtain ⟨S,safe,size⟩ := (localStep r lt).resolve_left (fun d => no (account mem hq deg d))
 have hn : q < vs.length := by
   have a := countBound vs (fun _ => True)
   have b := compare vs (f:=fun i => mark (E x) i + mark (fun j => j = x) i)
     (g:=mark (fun _ => True)) (by
       intro i;by_cases e : i = x
       · subst i;simp [mark,loop]
       simp [mark,e];split <;> omega)
   rw [addTotal] at b
   have c := contains mem (fun j => j = x) rfl
   have d := deg x
   unfold count at a c d
   omega
 have := radiusLarge hq hn hr
 exact ⟨S,safe,by omega⟩
end Expansion
