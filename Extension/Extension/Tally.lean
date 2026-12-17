import Breadth
namespace Tally
open Classical Critical Pieces Expansion Breadth
variable {V W : Type} {vs : List V} {P Q A : V → Prop} {x y : V}

theorem zero (l : List V) (p : ∀ i ∈ l, ¬ P i) : count l P = 0 := by
 induction l with
 | nil => rfl
 | cons i l ih =>
   change mark P i + count l P = 0
   rw [ih (fun _ m => p _ (List.mem_cons_of_mem _ m))]
   simp [mark,p i (by simp)]

theorem single (nd : vs.Nodup) (m : x ∈ vs) : count vs (fun i => i = x) = 1 := by
 induction vs with
 | nil => simp at m
 | cons i l ih =>
   obtain ⟨a,b⟩ := List.nodup_cons.mp nd
   change mark _ i + count l _ = 1
   by_cases e : i = x
   · subst i
     rw [zero (P:=fun j => j = x) l (fun j mj eq => a (eq ▸ mj))]
     simp [mark]
   rw [ih b ((List.mem_cons.mp m).resolve_left (Ne.symm e))]
   simp [mark,e]

theorem monotone (l : List V) (h : ∀ i, P i → Q i) : count l P ≤ count l Q := by
 apply Expansion.compare;intro i
 by_cases a : P i
 · simp [mark,a,h i a]
 simp [mark,a]

theorem remove (nd : vs.Nodup) (m : x ∈ vs) (a : P x) :
 count vs (fun i => P i ∧ i ≠ x) + 1 = count vs P := by
 rw [← single nd m]
 unfold count;rw [← addTotal]
 congr 1;funext i
 by_cases e : i = x
 · subst i;simp [mark,a]
 simp [mark,e]

theorem bound (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (l : List V)
 (sub : ∀ i, P i → i ∈ l) : count vs P ≤ l.length := by
 induction l generalizing P with
 | nil =>
   rw [zero vs (fun i _ m => by have := sub i m;simp at this)];simp
 | cons i l ih =>
   by_cases a : P i
   · have t := ih (P:=fun j => P j ∧ j ≠ i)
       (fun j m => (List.mem_cons.mp (sub j m.1)).resolve_left m.2)
     have := remove nd (fin i) a
     simp only [List.length_cons];omega
   have t := ih (P:=P) (fun j m => (List.mem_cons.mp (sub j m)).resolve_left
     (fun e => a (e ▸ m)))
   simp only [List.length_cons];omega

theorem pair (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (a : P x) (b : P y)
 (e : x ≠ y) (only : ∀ i, P i → i = x ∨ i = y) : count vs P = 2 := by
 have l := remove nd (fin x) a
 have eq : (fun i => P i ∧ i ≠ x) = (fun i => i = y) := by
   funext i;apply propext
   exact ⟨fun m => (only i m.1).resolve_left m.2,by rintro rfl;exact ⟨b,Ne.symm e⟩⟩
 rw [eq,single nd (fin y)] at l;omega

theorem sumMap (xs : List W) (f : W → V) (g : V → Nat) :
 total g (xs.map f) = total (fun a => g (f a)) xs := by
 induction xs <;> simp_all [total]

theorem exchangeSum (xs : List W) (ys : List V) (f : W → V → Nat) :
 total (fun a => total (f a) ys) xs = total (fun i => total (fun a => f a i) xs) ys := by
 induction xs with
 | nil =>
   change 0 = total (fun _ => 0) ys
   induction ys <;> simp only [total,Nat.zero_add] <;> first | assumption | rfl
 | cons a xs ih => simp only [total,ih,addTotal]

variable {q R r : Nat} {E : V → V → Prop} {o : V} {t : Tree E o r}

structure Valid (t : Tree E o r) (A : V → Prop) : Prop where
 sub : ∀ i, A i → ball E o r i
 ne : ∃ i, A i
 tree : Conn t.edge A
 shape : Complete E A ∨ (Thin E A ∧ Two E A)

theorem degreeClique (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (loop : ∀ i, ¬ E i i)
 (cl : Complete E A) (a : A x) :
 inside vs E A x + 1 = count vs A := by
 have eq : (fun j => A x ∧ E x j ∧ A j) = (fun j => A j ∧ j ≠ x) := by
   funext j;apply propext
   exact ⟨fun m => ⟨m.2.2,fun e => loop x (e ▸ m.2.1)⟩,
     fun m => ⟨a,cl _ _ a m.1 (Ne.symm m.2),m.1⟩⟩
 unfold inside;rw [eq];exact remove nd (fin x) a

theorem degreeCycle (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (thin : Thin E A)
 (two : Two E A) (a : A x) : inside vs E A x = 2 := by
 obtain ⟨i,j,ai,aj,xi,xj,ij⟩ := two x a
 apply pair nd fin (x:=i) (y:=j) ⟨a,xi,ai⟩ ⟨a,xj,aj⟩ ij
 intro v m
 by_cases h : v = i
 · exact .inl h
 exact .inr (thin x i j v a ai aj m.2.2 xi xj m.2.1 ij (Ne.symm h)).symm

theorem degreeForm (vs : List V) (E : V → V → Prop) (A : V → Prop) (d : Nat)
 (h : ∀ i, A i → inside vs E A i = d) :
 inside vs E A = fun i => d * mark A i := by
 funext i
 by_cases a : A i
 · simp [h i a,mark,a]
 have n : inside vs E A i = 0 := zero vs (fun _ _ m => a m.1)
 simp [n,mark,a]

noncomputable def row (vs : List V) (t : Tree E o r) (q : Nat) (A : V → Prop) : Part V :=
 ⟨mark (Child t A),inside vs E A,fun i => if q-1 ≤ inside vs E A i then mark A i else 0⟩

theorem fit (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (loop : ∀ i, ¬ E i i)
 (hq : 3 ≤ q) (color : ∃ c : V → Fin q, Girth.Proper E c) (good : Valid t A) :
 Fits vs q (row vs t q A) := by
 obtain ⟨v,av,topv⟩ := top good.sub good.tree good.ne
 have id : Child t A = fun i => A i ∧ i ≠ v := funext fun i => propext (topv i)
 let k := count vs (Child t A)
 have rank : k+1 = count vs A := by dsimp only [k];rw [id];exact remove nd (fin v) av
 have pack (d) (eq : inside vs E A = fun i => d*mark A i) :
     total (row vs t q A).packed vs = if q-1 ≤ d then count vs A else 0 := by
   have e : (row vs t q A).packed = fun i => if q-1 ≤ d then mark A i else 0 := by
     funext i
     by_cases a : A i <;> simp [row,eq,mark,a]
   rw [e];split
   · rfl
   have aux (l : List V) : total (fun _ => 0) l = 0 := by induction l <;> simp_all only [total,Nat.zero_add]
   exact aux vs
 constructor
 · change Piece q k (total (inside vs E A) vs) _
   rcases good.shape with cl|⟨thin,two⟩
   · obtain ⟨c,ok⟩ := color
     obtain ⟨L,e,n⟩ := cliqueShort ok cl av
     have sz := bound (P:=A) nd fin L (by rw [← e];exact fun _ m => m)
     have f := degreeForm vs E A k (by
       intro i a;have := degreeClique nd fin loop cl a;omega)
     rw [pack k f,f,scale]
     change Piece q k (k*count vs A) _
     rw [← rank,Nat.mul_comm k]
     by_cases b : k+1 < q
     · rw [if_neg (by omega : ¬ q-1 ≤ k)];exact .small k b
     rw [if_pos (by omega : q-1 ≤ k),show k+1 = q by omega,show k = q-1 by omega]
     exact .full
   have f := degreeForm vs E A 2 (fun _ a => degreeCycle nd fin thin two a)
   have b : 2 ≤ k := by
     have e := degreeCycle nd fin thin two av
     have l : inside vs E A v ≤ count vs (fun i => A i ∧ i ≠ v) :=
       monotone vs (fun i m => ⟨m.2.2,fun h => loop v (h ▸ m.2.1)⟩)
     rw [← id] at l
     exact e ▸ l
   rw [pack 2 f,f,scale]
   change Piece q k (2*count vs A) _
   rw [← rank]
   have e : (if q-1 ≤ 2 then k+1 else 0) = (if q = 3 then k+1 else 0) := by split <;> split <;> omega
   rw [e]
   exact .cycle k b
 intro i
 simp only [row,mark];split <;> first | (split <;> simp_all only [Nat.mul_one,Nat.mul_zero] <;> omega) | simp

def Pool (t : Tree E o r) (R : Nat) (A : V → Prop) :=
 Member E t.edge (ball E o r) R A ∨
 (∃ i j, ball E o r i ∧ ball E o r j ∧ E i j ∧ t.edge i j ∧
   (∀ B, Member E t.edge (ball E o r) R B → B i → ¬ B j) ∧
   ∀ v, A v ↔ v = i ∨ v = j)

theorem validity (s : Setup vs E t.edge q R) (m : Pool t R A) : Valid t A := by
 rcases m with ⟨a,i,ai⟩|⟨i,j,mi,mj,e,h,_,eq⟩
 · refine ⟨a.1.sub,⟨i,ai⟩,a.1.tree,?_⟩
   exact (shape s a.1 ai).imp_right (fun u => ⟨u,a.1.two⟩)
 have ai := (eq i).mpr (.inl rfl)
 have aj := (eq j).mpr (.inr rfl)
 have both {F : V → V → Prop} (f : F i j) (g : F j i) (u v) (a : A u) (b : A v) (ne : u ≠ v) : F u v := by
   rcases (eq u).mp a with rfl|rfl <;> rcases (eq v).mp b with rfl|rfl <;> first | exact f | exact g | exact False.elim (ne rfl)
 refine ⟨?_,⟨i,ai⟩,?_,.inl (both e (s.sym _ _ e))⟩
 · intro v a;rcases (eq v).mp a with rfl|rfl <;> assumption
 intro u v a b
 by_cases ne : u = v
 · subst v;exact .refl a
 exact .edge (.refl a) (both h (t.sym _ _ h) u v a b ne) b

theorem poolUnique {B : V → Prop} (s : Setup vs E t.edge q R)
 (a : Pool t R A) (b : Pool t R B) (ax : A x) (ay : A y) (bx : B x) (byy : B y)
 (ne : x ≠ y) : A = B := by
 have pairEq {F : V → Prop} {i j : V} (m : F x) (n : F y)
    (e : ∀ v, F v ↔ v = i ∨ v = j) :
    F = (fun v => v = x ∨ v = y) ∧ ((x = i ∧ y = j) ∨ (x = j ∧ y = i)) := by
   have ordr : (x = i ∧ y = j) ∨ (x = j ∧ y = i) := by
     rcases (e x).mp m with p|p <;> rcases (e y).mp n with l|l
     · exact False.elim (ne (p.trans l.symm))
     · exact .inl ⟨p,l⟩
     · exact .inr ⟨p,l⟩
     exact False.elim (ne (p.trans l.symm))
   refine ⟨?_,ordr⟩
   funext v;apply propext;rw [e]
   rcases ordr with ⟨p,l⟩|⟨p,l⟩ <;> simp [p,l,or_comm]
 have excl {F G : V → Prop} {i j} (m : F x) (n : F y)
    (e : ∀ v, F v ↔ v = i ∨ v = j)
    (no : ∀ C, Member E t.edge (ball E o r) R C → C i → ¬ C j)
    (g : Member E t.edge (ball E o r) R G) (u : G x) (v : G y) : False := by
   rcases (pairEq m n e).2 with ⟨p,l⟩|⟨p,l⟩
   · exact no G g (p ▸ u) (l ▸ v)
   exact no G g (l ▸ v) (p ▸ u)
 rcases a with ma|⟨i,j,_,_,_,_,no,e⟩ <;> rcases b with mb|⟨u,v,_,_,_,_,nn,f⟩
 · exact disjoint s ma.1 mb.1 ax bx ay byy ne
 · exact False.elim (excl bx byy f nn ma ax ay)
 · exact False.elim (excl ax ay e no mb bx byy)
 exact (pairEq ax ay e).1.trans (pairEq bx byy f).1.symm

theorem owner (s : Setup vs E t.edge q R) (h : r ≤ R)
 (mx : ball E o r x) (my : ball E o r y) (e : E x y) :
 ∃ A, Pool t R A ∧ A x ∧ A y := by
 rcases (splitPieces s (seeds t s.sym s.loop h)).2.2 x y mx my e with ⟨a,b⟩|⟨A,m,i,j,_⟩
 · exact ⟨fun v => v = x ∨ v = y,.inr ⟨x,y,mx,my,e,a,b,fun _ => Iff.rfl⟩,.inl rfl,.inr rfl⟩
 exact ⟨A,.inl m,i,j⟩

theorem select (l : List W) (p : W → Prop) : ∃ m : List W, m.Nodup ∧
 (∀ i, i ∈ m ↔ i ∈ l ∧ p i) := by
 induction l with
 | nil => exact ⟨[],by simp,by simp⟩
 | cons x l ih =>
   obtain ⟨m,nd,eq⟩ := ih
   by_cases a : p x ∧ x ∉ m
   · refine ⟨x::m,List.nodup_cons.mpr ⟨a.2,nd⟩,?_⟩
     intro i;by_cases e : i = x
     · subst i;simp [a.1]
     simp [e,eq]
   refine ⟨m,nd,?_⟩
   intro i;by_cases e : i = x
   · subst i;simp only [List.mem_cons_self,true_and]
     exact ⟨fun u => ((eq x).mp u).2,fun u => byContradiction fun v => a ⟨u,v⟩⟩
   simp [eq,e]

theorem enumerate (s : Setup vs E t.edge q R) (h : r ≤ R) :
 ∃ l : List (V → Prop), l.Nodup ∧ (∀ A ∈ l, Pool t R A) ∧
 ∀ i j, ball E o r i → ball E o r j → E i j → ∃ A ∈ l, A i ∧ A j := by
 let f := fun i j => if e : ball E o r i ∧ ball E o r j ∧ E i j then
   choose (owner s h e.1 e.2.1 e.2.2) else (fun _ => False)
 obtain ⟨l,d,m⟩ := select (vs.bind fun i => vs.map (f i)) (Pool t R)
 refine ⟨l,d,fun A a => ((m A).mp a).2,?_⟩
 intro i j a b e
 have p : Pool t R (f i j) ∧ f i j i ∧ f i j j := by
   simp only [f,dif_pos (show ball E o r i ∧ ball E o r j ∧ E i j from ⟨a,b,e⟩)]
   exact choose_spec (owner s h a b e)
 exact ⟨f i j,(m _).mpr ⟨List.mem_bind.mpr ⟨i,s.fin i,List.mem_map.mpr ⟨j,s.fin j,rfl⟩⟩,p.1⟩,p.2⟩

theorem indicator {l : List W} (nd : l.Nodup) (f : W → Prop) (b : Prop)
 (uniq : ∀ i ∈ l, ∀ j ∈ l, f i → f j → i = j)
 (iff : b ↔ ∃ i ∈ l, f i) :
 count l f = if b then 1 else 0 := by
 split
 · rename_i h
   obtain ⟨i,m,p⟩ := iff.mp h
   have t := remove nd m p
   have z : count l (fun j => f j ∧ j ≠ i) = 0 :=
     zero l (fun j a u => u.2 (uniq j a i m u.1 p))
   omega
 rename_i h
 exact zero l (fun j a u => h (iff.mpr ⟨j,a,u⟩))

theorem decompose (s : Setup vs E t.edge q R) (nd : vs.Nodup) (h : r ≤ R) (hq : 3 ≤ q) :
 Decomposed vs E q o (ball E o r) := by
 obtain ⟨l,d,ok,cov⟩ := enumerate s h
 have sub (A) (m : A ∈ l) := (validity s (ok A m)).sub
 refine ⟨l.map (row vs t q),?_,?_,?_⟩
 · intro a m;obtain ⟨A,b,rfl⟩ := List.mem_map.mp m
   exact fit nd s.fin s.loop hq s.color (validity s (ok A b))
 · intro i
   unfold column;rw [sumMap]
   let f := fun (A : V → Prop) j => mark (fun z => A i ∧ E i z ∧ A z) j
   change total (fun A => total (f A) vs) l = _
   rw [exchangeSum]
   unfold inside count
   congr 1;funext j
   change count l (fun A => A i ∧ E i j ∧ A j) = _
   apply indicator d
   · intro A ma B mb a b
     exact poolUnique s (ok A ma) (ok B mb) a.1 a.2.2 b.1 b.2.2
       (by intro eq;subst j;exact s.loop i a.2.1)
   constructor
   · rintro ⟨a,e,b⟩
     obtain ⟨A,m,u,v⟩ := cov i j a b e
     exact ⟨A,m,u,e,v⟩
   rintro ⟨A,m,u,e,v⟩
   exact ⟨sub A m i u,e,sub A m j v⟩
 intro i
 unfold column;rw [sumMap]
 change count l (fun A => Child t A i) + _ ≤ _
 have g := indicator d (fun A => Child t A i) (∃ A ∈ l, Child t A i)
   (fun A ma B mb a b => poolUnique s (ok A ma) (ok B mb) a.1 a.2.2 b.1 b.2.2
     (fun eq => s.loop i (show E i i from (by have e := (t.step i (sub A ma _ a.1) a.2.1).2.1;rw [← eq] at e;exact e)))) Iff.rfl
 rw [g]
 split
 · rename_i b;obtain ⟨A,m,a⟩ := b
   simp [mark,a.2.1,sub A m _ a.1]
 by_cases e : i = o
 · subst i
   have b := bigger (E:=E) (o:=o) (x:=o) (n:=0) (by simp [ball]) (Nat.zero_le r)
   simp [mark,b]
 simp [mark,e]

theorem index (l : List V) (P : V → Prop) (hq : 0 < q) (cap : count l P ≤ q) :
 ∃ f : V → Fin q, ∀ i j, i ∈ l → j ∈ l → P i → P j → f i = f j → i = j := by
 induction l generalizing q with
 | nil => exact ⟨fun _ => ⟨0,hq⟩,by simp⟩
 | cons a l ih =>
   change mark P a + count l P ≤ q at cap
   by_cases pa : P a
   · have one : mark P a = 1 := if_pos pa
     by_cases big : 1 < q
     · obtain ⟨f,inj⟩ := ih (q:=q-1) (by omega) (by omega)
       let g := fun i => if i = a then (⟨0,hq⟩ : Fin q) else ⟨(f i).val+1,by have := (f i).isLt;omega⟩
       refine ⟨g,?_⟩
       intro i j mi mj pi pj eq
       have e := congrArg Fin.val eq
       by_cases ia : i = a
       · by_cases ja : j = a
         · exact ia.trans ja.symm
         simp [g,ia,ja] at e
       by_cases ja : j = a
       · simp [g,ia,ja] at e
       apply inj i j ((List.mem_cons.mp mi).resolve_left ia) ((List.mem_cons.mp mj).resolve_left ja) pi pj
       apply Fin.ext
       simpa [g,ia,ja] using e
     have only (i) (mi : i ∈ a::l) (p : P i) : i = a := by
       rcases List.mem_cons.mp mi with h|h
       · exact h
       have := contains h P p;omega
     exact ⟨fun _ => ⟨0,hq⟩,fun i j mi mj pi pj _ => (only i mi pi).trans (only j mj pj).symm⟩
   obtain ⟨f,inj⟩ := ih hq (by omega)
   exact ⟨f,fun i j mi mj pi pj => inj i j
     ((List.mem_cons.mp mi).resolve_left (fun e => pa (e ▸ pi)))
     ((List.mem_cons.mp mj).resolve_left (fun e => pa (e ▸ pj))) pi pj⟩

theorem smallRegion (vs : List V) (nd : vs.Nodup) (fin : ∀ i, i ∈ vs)
 (E : V → V → Prop) (sym : ∀ i j, E i j → E j i) (loop : ∀ i, ¬ E i i)
 (deg : ∀ i, count vs (E i) = q) (o : V) (hq : 3 ≤ q)
 (color : ∃ c : V → Fin q, Girth.Proper E c) (hr : Radius q vs.length R) :
 ∃ S, Cubic.Safe E q S ∧ S.length ≤ 4*R+2 := by
 apply byContradiction;intro no
 have cap (i) : ∃ idx : V → Fin q, Partial.Small (E i) idx := by
   obtain ⟨f,h⟩ := index vs (E i) (show 0 < q by omega) (Nat.le_of_eq (deg i))
   exact ⟨f,⟨fun a b => h a b (fin a) (fin b)⟩⟩
 have hn : q < vs.length := by
   have e := remove (P:=fun _ => True) nd (fin o) trivial
   have b := countBound vs (fun _ => True)
   have l := monotone (P:=E o) (Q:=fun i => True ∧ i ≠ o) vs
     (fun i a => ⟨trivial,by intro eq;subst i;exact loop o a⟩)
   rw [deg] at l;exact Nat.lt_of_succ_le (Nat.le_trans (Nat.succ_le_succ l) (Nat.le_trans (Nat.le_of_eq e) b))
 obtain ⟨d,h,fail⟩ := escapes vs E sym loop deg o (fin o) hq hr
 obtain ⟨tree⟩ := build E o d
 have s : Setup vs E tree.edge q R :=
   ⟨fin,sym,loop,tree.sym,cap,color,radiusLarge hq hn hr,fun S a b => no ⟨S,a,b⟩⟩
 exact fail (account (fin o) hq deg (decompose s nd (by omega) hq))
end Tally
