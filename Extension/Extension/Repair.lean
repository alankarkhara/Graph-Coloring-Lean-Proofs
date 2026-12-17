import Obstacle
import Examples
namespace Repair
open Classical Partial Locality Obstacle Girth Expansion Switch Tally Breadth
variable {V : Type} {E : V → V → Prop} {S L : V → Prop} {u v : V} {q d n : Nat}
 {vs : List V}

theorem bgProper (h : 2 ≤ q) (side : ∀ x y, E x y → (L x ↔ ¬ L y)) :
 Proper E (background L q h) := by
 intro x y e eq
 have t := congrArg Fin.val eq
 by_cases l : L x
 · simp [background,l,(side x y e).mp l] at t
 simp [background,l,(by exact byContradiction (fun b => l ((side x y e).mpr b)) : L y)] at t

theorem lowPatch (hn : 2 ≤ n) (sym : Sym E) (sq : SquareFree E)
 (side : ∀ x y, E x y → (L x ↔ ¬ L y))
 (su : S u) (deg : Supply (E u) (n+2))
 (few : Few (fun x => E u x ∧ S x)) :
 Patch E S (background L (n+1) (by omega)) u := by
 obtain ⟨w,h⟩ := display (discard deg S few) (by omega)
 let bg := background L (n+1) (by omega)
 let top : Fin (n+1) := ⟨2,by omega⟩
 let edit := fun x => ∃ z, E u z ∧ E z x ∧ w z = bg u
 let c := fun x => if E u x then w x else if edit x then top else bg x
 have same {x y z} (e : E x y) (a : E y z) : L x ↔ L z := by
   rw [side _ _ e,side _ _ a,not_not]
 have conflict {x y} (e : E x y) (a : L x ↔ L y) : False :=
   iff_not_self (a.symm.trans (side x y e))
 have fixed {x} (m : edit x) : L u ↔ L x := by
   obtain ⟨_,a,b,_⟩ := m;exact same a b
 have spare (x) : top ≠ bg x := by
   intro e;have p := congrArg Fin.val e
   by_cases a : L x <;> simp [bg,background,top,a] at p
 have force {x y} (a : E u x) (e : E x y) (out : ¬ S y) : c x ≠ c y := by
   have b := same a e
   have no : ¬ E u y := fun z => conflict z b
   have eq : bg u = bg y := by simp [bg,background,b]
   simp only [c,if_pos a,if_neg no]
   split
   · rename_i m
     obtain ⟨z,uz,zy,wz⟩ := m
     have xz : x = z := by
       apply byContradiction;intro ne
       have yu := sq y u x z (sym _ _ e) (sym _ _ zy) a uz ne
       exact out (yu.symm ▸ su)
     subst z;rw [wz];exact Ne.symm (spare u)
   rename_i m
   exact fun k => m ⟨x,a,e,k.trans eq.symm⟩
 refine ⟨c,?_,?_,?_⟩
 · intro x y e ox oy
   by_cases a : E u x
   · exact force a e oy
   by_cases b : E u y
   · exact Ne.symm (force b (sym _ _ e) ox)
   simp only [c,if_neg a,if_neg b]
   split <;> split
   · rename_i i j;exact False.elim (conflict e ((fixed i).symm.trans (fixed j)))
   · exact spare y
   · exact Ne.symm (spare x)
   exact bgProper _ side x y e
 · intro x far
   have a : ¬ E u x := fun e => far (.inl (.inl (.inr ⟨u,rfl,e⟩)))
   have b : ¬ edit x := by
     rintro ⟨z,p,t,_⟩;exact far (.inl (.inr ⟨z,.inr ⟨u,rfl,p⟩,t⟩))
   simp [c,a,b,bg]
 intro f pr matchAt
 obtain ⟨x,⟨e,out⟩,eq⟩ := h (f u)
 apply pr u x e
 rw [matchAt x out (.inl (.inl (.inr ⟨u,rfl,e⟩)))]
 simp [c,e,eq]

noncomputable def Center (vs : List V) (E : V → V → Prop) (S : V → Prop) (x : V) :=
 S x ∧ (inside vs E S x ≤ 1 ∨ (inside vs E S x = 2 ∧
   ∃ y, S y ∧ E x y ∧ inside vs E S y = 2))
noncomputable def Residual (vs : List V) (E : V → V → Prop) (S : V → Prop) (x : V) :=
 S x ∧ inside vs E S x = 2 ∧ ¬ Center vs E S x

theorem density (sym : Sym E) (sparse : 5*arcs vs E S S ≤ 11*count vs S) :
 count vs S ≤ 12*count vs (Center vs E S) := by
 let B := Residual vs E S
 let A := Center vs E S
 let D := inside vs E S
 let edge := fun i j => mark (fun v => S i ∧ E i v ∧ S v) j
 let f := fun i j => if B i then edge i j else 0
 have row (i) : total (f i) vs = 2 * mark B i := by
   by_cases a : B i
   · have eq : total (edge i) vs = 2 := a.2.1
     simp only [f,if_pos a,eq,mark,Nat.mul_one]
   have z (l : List V) : total (f i) l = 0 := by
     induction l with
     | nil => rfl
     | cons j l ih => rw [total,ih];simp [f,a]
   simp [z,mark,a]
 have localBound (i j) : f i j + f j i ≤ edge i j := by
   by_cases a : S i ∧ E i j ∧ S j
   · have dis : B i → ¬ B j := fun u v => u.2.2 ⟨a.1,.inr ⟨u.2.1,j,a.2.2,a.2.1,v.2.1⟩⟩
     by_cases b : B i
     · simp [f,b,dis b]
     by_cases c : B j <;> simp [f,b,c,edge,mark,a.1,a.2.1,a.2.2,sym _ _ a.2.1]
   have b : ¬ (S j ∧ E j i ∧ S i) := fun p => a ⟨p.2.2,sym _ _ p.2.1,p.1⟩
   have t : edge i j = 0 := if_neg a
   have u : edge j i = 0 := if_neg b
   simp [f,t,u]
 have bnd : 4*count vs B ≤ arcs vs E S S := by
   have sum := Expansion.compare vs (fun i => Expansion.compare vs (localBound i))
   simp only [addTotal] at sum
   rw [← exchangeSum vs vs f,funext row,scale] at sum
   change 2*count vs B + 2*count vs B ≤ arcs vs E S S at sum
   omega
 have point (i) : 3*mark S i ≤ D i + 3*mark A i + mark B i := by
   by_cases a : S i
   · by_cases c : A i
     · simp [mark,a,c];omega
     have d : ¬ D i ≤ 1 := fun m => c ⟨a,.inl m⟩
     by_cases e : D i = 2
     · have b : B i := ⟨a,e,c⟩
       simp [mark,a,b,e]
     rw [show mark S i = 1 from if_pos a];omega
   simp [mark,a]
 have s := Expansion.compare vs point
 rw [scale,addTotal,addTotal,scale] at s
 change 3*count vs S ≤ arcs vs E S S + 3*count vs (Center vs E S) + count vs B at s
 omega

def layerAt (E : V → V → Prop) (u : V) (r : Nat) (x : V) :=
 ¬ ball E u r x ∧ ∃ i, ball E u r i ∧ E i x

theorem coverCount {W : Type} (ws : List W) (P : V → Prop) (A : W → Prop)
 (F : W → V → Prop) (M : Nat)
 (hit : ∀ x, P x → ∃ i ∈ ws, A i ∧ F i x)
 (cap : ∀ i, A i → count vs (F i) ≤ M) :
 count vs P ≤ M * count ws A := by
 let f := fun i x => if A i then mark (F i) x else 0
 have b : count vs P ≤ total (fun x => total (fun i => f i x) ws) vs := by
   apply Expansion.compare;intro x
   by_cases a : P x
   · obtain ⟨i,m,p,e⟩ := hit x a
     have h := contains m (fun j => A j ∧ F j x) ⟨p,e⟩
     have eq : (fun j => f j x) = mark (fun j => A j ∧ F j x) := by
       funext j;by_cases t : A j <;> simp [f,mark,t]
     rw [eq,show mark P x = 1 from if_pos a];exact h
   rw [show mark P x = 0 from if_neg a];exact Nat.zero_le _
 rw [← exchangeSum ws vs f] at b
 apply Nat.le_trans b
 unfold count;rw [← scale]
 apply Expansion.compare;intro i
 by_cases a : A i
 · simp only [f,if_pos a,mark,Nat.mul_one];exact cap i a
 have z (l : List V) : total (f i) l = 0 := by
   induction l with
   | nil => rfl
   | cons j l ih => rw [total,ih];simp [f,a]
 rw [z];exact Nat.zero_le _

theorem shell (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (sym : Sym E)
 (deg : ∀ i, count vs (E i) = d) (u : V) (r : Nat) :
 count vs (layerAt E u r) ≤ d * (d-1)^r := by
 induction r with
 | zero =>
   simp only [Nat.pow_zero,Nat.mul_one,← deg u]
   apply Tally.monotone;intro x m
   obtain ⟨i,p,e⟩ := m.2
   have eq : i = u := p
   exact eq ▸ e
 | succ r ih =>
   rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ (d-1)]
   apply Nat.le_trans _ (Nat.mul_le_mul_left (d-1) ih)
   let F := fun i x => E i x ∧ ¬ ball E u (r+1) x
   apply coverCount vs _ _ F
   · intro x m
     obtain ⟨no,i,p,e⟩ := m
     have a : ¬ ball E u r i := fun b => no (.inr ⟨i,b,e⟩)
     exact ⟨i,fin i,⟨a,Or.resolve_left p a⟩,e,no⟩
   intro i a
   obtain ⟨j,m,e⟩ := a.2
   have cut := Tally.remove nd (fin j) (P:=E i) (sym _ _ e)
   rw [deg] at cut
   have le : count vs (F i) ≤ count vs (fun x => E i x ∧ x ≠ j) :=
     Tally.monotone vs (fun x h => ⟨h.1,fun eq => h.2 (.inl (eq.symm ▸ m))⟩)
   omega

def volumeBound (d : Nat) : Nat → Nat
 | 0 => 1
 | r+1 => volumeBound d r + d*(d-1)^r

theorem moore (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (sym : Sym E)
 (deg : ∀ i, count vs (E i) = d) (u : V) (r : Nat) :
 count vs (ball E u r) ≤ volumeBound d r := by
 induction r with
 | zero => exact Nat.le_of_eq (Tally.single nd (fin u))
 | succ r ih =>
   rw [layer,volumeBound]
   exact Nat.add_le_add ih (shell nd fin sym deg u r)

theorem route (m : ball E u n v) : ∃ l, Path E u v l ∧ l ≤ n := by
 induction n generalizing v with
 | zero => have eq : v = u := m;subst v;exact ⟨0,.start trivial,by omega⟩
 | succ n ih =>
   rcases m with a|⟨x,a,e⟩
   · obtain ⟨l,w,r⟩ := ih a;exact ⟨l,w,by omega⟩
   obtain ⟨l,w,r⟩ := ih a
   exact ⟨_,.next w e trivial,by omega⟩

theorem reverseBall (sym : Sym E) (m : ball E u n v) : ball E v n u := by
 obtain ⟨l,w,r⟩ := route m
 exact bigger (toBall (back sym w)) r

def Apart (E : V → V → Prop) (P : V → Prop) :=
 ∀ i j, P i → P j → ball E i 7 j → i = j

theorem pack (vs : List V) (fin : ∀ i, i ∈ vs) (sym : Sym E) (A : V → Prop) :
 ∃ P : V → Prop, (∀ i, P i → A i) ∧ Apart E P ∧ ∀ i, A i → ∃ j, P j ∧ ball E j 7 i := by
 let F := fun P : V → Prop => (∀ i, P i → A i) ∧ Apart E P
 obtain ⟨P,⟨⟨sub,ap⟩,maximal⟩,_⟩ := Pieces.enlarge vs fin F (fun _ => False)
   ⟨fun _ e => e.elim,fun _ _ e => e.elim⟩
 refine ⟨P,sub,ap,?_⟩
 intro i a
 apply byContradiction;intro no
 let Q := fun j => P j ∨ j = i
 have good : F Q := by
   refine ⟨fun j h => h.elim (sub j) (fun eq => eq.symm ▸ a),?_⟩
   intro j l m n b
   rcases m with p|rfl <;> rcases n with q|rfl
   · exact ap _ _ p q b
   · exact False.elim (no ⟨_,p,b⟩)
   · exact False.elim (no ⟨_,q,reverseBall sym b⟩)
   rfl
 have eq := maximal Q good (fun _ h => .inl h)
 have pi : P i := eq.symm ▸ (show Q i from .inr rfl)
 exact no ⟨i,pi,bigger (n:=0) (by simp [ball]) (by omega)⟩

variable {P : V → Prop} {x y : V}

theorem overlap (sym : Sym E) (ap : Apart E P) (pu : P u) (pv : P v)
 (a : ball E u 3 x) (b : ball E v 3 y) (near : x = y ∨ E x y) : u = v := by
 obtain ⟨i,w,m⟩ := route a
 obtain ⟨j,z,l⟩ := route b
 apply ap _ _ pu pv
 rcases near with rfl|e
 · exact bigger (toBall (concat w (back sym z))) (by omega)
 exact bigger (toBall (concat (.next w e trivial) (back sym z))) (by omega)

def Changed (S : V → Prop) (c f : V → Fin q) := fun x => ¬ S x ∧ f x ≠ c x

theorem assemble (vs : List V) (fin : ∀ i, i ∈ vs) (nd : vs.Nodup) (sym : Sym E)
 (ap : Apart E P) (bg : V → Fin q) (pr : Proper E bg)
 (patches : ∀ i, P i → Patch E S bg i) :
 ∃ c : V → Fin q, Exterior E S c ∧ ∀ f, Proper E f → count vs P ≤ count vs (Changed S c f) := by
 let paint := fun i => if a : P i then choose (patches i a) else bg
 have spec (i) (a : P i) : Exterior E S (paint i) ∧
     (∀ x, ¬ ball E i 3 x → paint i x = bg x) ∧
     ∀ f, Proper E f → (∀ x, ¬ S x → ball E i 3 x → f x = paint i x) → False := by
   simp only [paint,dif_pos a];exact choose_spec (patches i a)
 let hit := fun x => ∃ i, P i ∧ ball E i 3 x
 let c := fun x => if a : hit x then paint (choose a) x else bg x
 have agree (i x y) (a : P i) (m : ball E i 3 x) (b : x = y ∨ E x y) : c y = paint i y := by
   dsimp only [c];split
   · rename_i t
     have h := choose_spec t
     exact congrArg (fun j => paint j y) (overlap sym ap a h.1 m h.2 b).symm
   rename_i t
   exact ((spec i a).2.1 y (fun l => t ⟨i,a,l⟩)).symm
 refine ⟨c,?_,?_⟩
 · have edge (x y) (e : E x y) (sx : ¬ S x) (sy : ¬ S y) (a : hit x) : c x ≠ c y := by
     obtain ⟨i,p,m⟩ := a
     rw [agree i x x p m (.inl rfl),agree i x y p m (.inr e)]
     exact (spec i p).1 x y e sx sy
   intro x y e sx sy
   by_cases a : hit x
   · exact edge x y e sx sy a
   by_cases b : hit y
   · exact Ne.symm (edge y x (sym _ _ e) sy sx b)
   simp only [c,dif_neg a,dif_neg b];exact pr x y e
 intro f good
 have hitChange (i) (a : P i) : ∃ x, Changed S c f x ∧ ball E i 3 x := by
   apply byContradiction;intro no
   apply (spec i a).2.2 f good
   intro x out m
   rw [← agree i x x a m (.inl rfl)]
   exact byContradiction fun ne => no ⟨x,⟨out,ne⟩,m⟩
 have h := coverCount (vs:=vs) vs P (Changed S c f) (fun x i => P i ∧ ball E i 3 x) 1
   (by intro i a;obtain ⟨x,t,m⟩ := hitChange i a;exact ⟨x,fin x,t,a,m⟩)
 rw [Nat.one_mul] at h
 apply h
 intro x _
 by_cases a : hit x
 · obtain ⟨i,p,m⟩ := a
   rw [← Tally.single nd (fin i)]
   exact Tally.monotone vs (fun j b => overlap sym ap b.1 p b.2 m (.inl rfl))
 exact Nat.le_trans (Nat.le_of_eq (Tally.zero vs (fun i _ b => a ⟨i,b⟩))) (Nat.zero_le _)

theorem few (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (cap : count vs P ≤ 1) : Few P := by
 intro x y a b
 apply byContradiction;intro ne
 have p := Tally.remove nd (fin y) b
 have l := contains (fin x) (fun i => P i ∧ i ≠ y) ⟨a,ne⟩
 omega

theorem supply (nd : vs.Nodup) (cap : n ≤ count vs P) : Supply P n := by
 obtain ⟨f,h⟩ := Examples.numbered vs nd P
 have get (a : Fin n) := h a.val (Nat.lt_of_lt_of_le a.isLt cap)
 let w := fun a => choose (get a)
 have ok (a) : w a ∈ vs ∧ P (w a) ∧ f (w a) = a.val := choose_spec (get a)
 exact ⟨w,fun a => (ok a).2.1,fun a b eq =>
   Fin.ext ((ok a).2.2.symm.trans ((congrArg f eq).trans (ok b).2.2))⟩

theorem centerPatch (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (sym : Sym E)
 (sq : SquareFree E) (six : NoHex E)
 (side : ∀ x y, E x y → (L x ↔ ¬ L y)) (hn : 2 ≤ n)
 (deg : ∀ i, n+2 ≤ count vs (E i)) (a : Center vs E S u) :
 Patch E S (background L (n+1) (by omega)) u := by
 have eq (i) (m : S i) : inside vs E S i = count vs (fun j => E i j ∧ S j) := by simp [inside,m]
 have twin (i j) (mi : S i) (mj : S j) (ij : E i j) (b : inside vs E S i = 2) :
     Twin E S i j := by
   have t := Tally.remove (P:=fun z => E i z ∧ S z) nd (fin j) ⟨ij,mj⟩
   rw [eq i mi] at b
   have small := few nd fin (P:=fun z => (E i z ∧ S z) ∧ z ≠ j) (by rw [b] at t;exact Nat.le_of_succ_le_succ (Nat.le_of_eq t))
   exact fun x y p r => small x y ⟨⟨p.1,p.2.1⟩,p.2.2⟩ ⟨⟨r.1,r.2.1⟩,r.2.2⟩
 obtain ⟨su,b|⟨du,v,sv,e,dv⟩⟩ := a
 · rw [eq u su] at b
   exact lowPatch hn sym sq side su (supply nd (deg u)) (few nd fin b)
 exact pairPatch hn sym sq six L side u v su sv e (supply nd (deg u)) (supply nd (deg v))
   (twin u v su sv e du) (twin v u sv su (sym _ _ e) dv)

theorem proportional (vs : List V) (nd : vs.Nodup) (fin : ∀ i, i ∈ vs)
 (sym : Sym E) (sq : SquareFree E) (six : NoHex E)
 (side : ∀ x y, E x y → (L x ↔ ¬ L y)) (hq : 3 ≤ q) (hd : q < d)
 (deg : ∀ i, count vs (E i) = d)
 (sparse : 5*arcs vs E S S ≤ 11*count vs S) :
 ∃ c : V → Fin q, Exterior E S c ∧ ∀ f, Proper E f →
 count vs S ≤ (12 * volumeBound d 7) * count vs (Changed S c f) := by
 cases q with
 | zero => omega
 | succ n =>
   obtain ⟨P,sub,ap,hit⟩ := pack vs fin sym (Center vs E S)
   have near := coverCount (vs:=vs) vs (Center vs E S) P (fun i => ball E i 7) (volumeBound d 7)
     (by intro x a;obtain ⟨i,b,m⟩ := hit x a;exact ⟨i,fin i,b,m⟩)
     (fun i _ => moore nd fin sym deg i 7)
   have cap (i) : n+2 ≤ count vs (E i) := by rw [deg];omega
   obtain ⟨c,ok,b⟩ := assemble vs fin nd sym ap (background L (n+1) (by omega))
     (bgProper _ side) (fun i m => centerPatch nd fin sym sq six side (by omega) cap (sub i m))
   refine ⟨c,ok,fun f pr => ?_⟩
   rw [Nat.mul_assoc]
   exact Nat.le_trans (density sym sparse) (Nat.mul_le_mul_left 12
     (Nat.le_trans near (Nat.mul_le_mul_left _ (b f pr))))

theorem cycleTests (sym : Sym E) (side : ∀ x y, E x y → (L x ↔ ¬ L y))
 (h : High E 8) : SquareFree E ∧ NoHex E := by
 have ne {a b} (e : E a b) : a ≠ b := by
   intro eq;subst b;exact iff_not_self (side a a e)
 have skip {a b c d} (ab : E a b) (bc : E b c) (cd : E c d) : a ≠ d := by
   intro eq;subst d
   have p := side a b ab
   rw [side _ _ bc,side _ _ cd,not_not] at p
   exact iff_not_self p
 constructor
 · intro a c b d ab ad cb cd bd
   apply byContradiction;intro ac
   have g : Growth E [b,c,d] := .add (.add (.root d)
     (by simp [ne cd]) (by simp) cd) (by simp [Ne.symm (ne cb),bd])
     (List.mem_cons_self ..) (sym _ _ cb)
   exact bd (h g (by simp) (by simp [ne ab,ac,ne ad]) (by simp) (by simp) ab ad)
 intro a b c d e f ab bc cd de ef fa ac bd ce df ea fb
 have g2 : Growth E [e,f] := .add (.root f) (by simp [ne ef]) (by simp) ef
 have g3 : Growth E [d,e,f] := .add g2 (by simp [ne de,df]) (List.mem_cons_self ..) de
 have g4 : Growth E [c,d,e,f] := .add g3 (by simp [ne cd,ce,skip cd de ef]) (List.mem_cons_self ..) cd
 have g5 : Growth E [b,c,d,e,f] := .add g4 (by simp [ne bc,bd,skip bc cd de,Ne.symm fb])
   (List.mem_cons_self ..) bc
 exact fb (h g5 (by simp) (by simp [ne ab,ac,skip ab bc cd,Ne.symm ea,Ne.symm (ne fa)])
   (by simp) (by simp) (sym _ _ fa) ab)

theorem uniform (vs : List V) (nd : vs.Nodup) (fin : ∀ i, i ∈ vs)
 (sym : Sym E) (side : ∀ x y, E x y → (L x ↔ ¬ L y)) (high : High E 8)
 (hq : 3 ≤ q) (hd : q < d) (deg : ∀ i, count vs (E i) = d)
 (limit : Nat) (sparse : ∀ A, count vs A ≤ limit → 5*arcs vs E A A ≤ 11*count vs A) :
 (∀ A, count vs A ≤ limit →
   ∃ c : V → Fin q, Exterior E A c ∧ ∀ f, Proper E f →
     count vs A ≤ (12 * volumeBound d 7) * count vs (Changed A c f)) ∧
 (∀ T, Cubic.Safe E q T → limit < T.length) := by
 obtain ⟨sq,six⟩ := cycleTests sym side high
 have solve (A) (m : count vs A ≤ limit) :=
   proportional vs nd fin sym sq six side hq hd deg (sparse A m)
 refine ⟨solve,?_⟩
 intro T safe
 apply byContradiction;intro no
 let A := fun x => x ∈ T
 have b := Tally.bound (P:=A) nd fin T (fun _ m => m)
 obtain ⟨c,ok,r⟩ := solve A (by omega)
 obtain ⟨f,pr,fix⟩ := safe.2 c (fun i j a b e => ok i j e a b)
 have cost := r f pr
 have z : count vs (Changed A c f) = 0 := Tally.zero vs (fun i _ m => m.2 (fix i m.1))
 rw [z,Nat.mul_zero] at cost
 obtain ⟨i,m⟩ := safe.1
 have := contains (fin i) A m
 omega
end Repair
