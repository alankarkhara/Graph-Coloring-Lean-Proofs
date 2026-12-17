import Tally
namespace Switch
open Classical Breadth Girth Expansion Tally
variable {V : Type} {E F : V → V → Prop} {a b x y u v : V} {k n : Nat}
def Sym (E : V → V → Prop) := ∀ i j, E i j → E j i
def Pair (a b i j : V) := (i = a ∧ j = b) ∨ (i = b ∧ j = a)
def Add (E : V → V → Prop) (a b i j : V) := E i j ∨ Pair a b i j
def Cut (E : V → V → Prop) (a b i j : V) := E i j ∧ ¬ Pair a b i j
abbrev Path (E : V → V → Prop) (i j : V) := Trip E (fun _ => True) i j
def Far (E : V → V → Prop) (k : Nat) (i j : V) :=
 ∀ {n}, Path E i j n → k ≤ n+1
def Long (E : V → V → Prop) (k : Nat) :=
 ∀ i j, E i j → Far (Cut E i j) k i j

theorem flip (p : Pair a b x y) : Pair a b y x :=
 p.elim (fun h => .inr h.symm) (fun h => .inl h.symm)
theorem addSym (s : Sym E) : Sym (Add E a b) :=
 fun i j h => h.imp (s i j) flip
theorem cutSym (s : Sym E) : Sym (Cut E a b) :=
 fun i j h => ⟨s i j h.1,fun p => h.2 (flip p)⟩
theorem lift (sub : ∀ i j, E i j → F i j) (p : Path E x y n) : Path F x y n := by
 induction p with
 | start => exact .start trivial
 | next _ e _ ih => exact .next ih (sub _ _ e) trivial
theorem one (h : E x y) : Path E x y 1 := .next (.start trivial) h trivial
theorem cutLong (h : Long E k) : Long (Cut E a b) k := by
 intro i j e m p
 exact h i j e.1 (lift (fun _ _ z => ⟨z.1.1,z.2⟩) p)

def Via (E : V → V → Prop) (x y a b : V) (n : Nat) :=
 ∃ i j, Path E x a i ∧ Path E b y j ∧ i+1+j ≤ n

theorem splitPath (sub : ∀ i j, F i j → Add E a b i j) (w : Path F x y n) :
 (∃ m, Path E x y m ∧ m ≤ n) ∨ Via E x y a b n ∨ Via E x y b a n := by
 induction w with
 | start => exact .inl ⟨0,.start trivial,Nat.le_refl _⟩
 | @next u v m _ e _ ih =>
   rcases sub u v e with old|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · rcases ih with ⟨i,p,h⟩|⟨i,j,p,q,h⟩|⟨i,j,p,q,h⟩
     · exact .inl ⟨_,.next p old trivial,by omega⟩
     · exact .inr (.inl ⟨_,_,p,.next q old trivial,by omega⟩)
     exact .inr (.inr ⟨_,_,p,.next q old trivial,by omega⟩)
   · rcases ih with ⟨i,p,h⟩|⟨i,j,p,_,h⟩|⟨i,j,p,_,h⟩
     · exact .inr (.inl ⟨_,_,p,.start trivial,by omega⟩)
     · exact .inr (.inl ⟨_,_,p,.start trivial,by omega⟩)
     exact .inl ⟨_,p,by omega⟩
   rcases ih with ⟨i,p,h⟩|⟨i,j,p,_,h⟩|⟨i,j,p,_,h⟩
   · exact .inr (.inr ⟨_,_,p,.start trivial,by omega⟩)
   · exact .inl ⟨_,p,by omega⟩
   exact .inr (.inr ⟨_,_,p,.start trivial,by omega⟩)

theorem addLong (s : Sym E) (h : Long E k) (f : Far E k a b) : Long (Add E a b) k := by
 intro i j e m w
 have old {i j} (p : Path (Cut (Add E a b) a b) i j m) : Path E i j m :=
   lift (fun _ _ z => z.1.resolve_right z.2) p
 rcases e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 · have sub (x y) (z : Cut (Add E a b) i j x y) : Add (Cut E i j) a b x y :=
     z.1.imp_left (fun r => ⟨r,z.2⟩)
   have drop (x y) (p : Cut E i j x y) := p.1
   rcases splitPath sub w with ⟨l,p,d⟩|⟨l,r,p,q,d⟩|⟨l,r,p,q,d⟩
   · have := h i j e p;omega
   · have := f (concat (.next (back s (lift drop p)) e trivial) (back s (lift drop q)));omega
   have := f (concat (.next (lift drop q) (s i j e) trivial) (lift drop p));omega
 · exact f (old w)
 exact f (back s (lift (fun _ _ z => z.1.resolve_right (fun p => z.2 p.symm)) w))

def Switched (E : V → V → Prop) (x y u v : V) := Add (Add (Cut E u v) x u) y v

theorem switching (s : Sym E) (h : Long E k) (uv : E u v)
 (xu : Far E k x u) (yu : Far E k y u) (yv : Far E k y v) :
 Long (Switched E x y u v) k := by
 have f : Far (Cut E u v) k x u := fun p => xu (lift (fun _ _ z => z.1) p)
 apply addLong (addSym (cutSym s)) (addLong (cutSym s) (cutLong h) f)
 intro m w
 have drop (i j) (p : Cut E u v i j) := p.1
 rcases splitPath (E:=Cut E u v) (a:=x) (b:=u) (fun _ _ e => e) w with
    ⟨i,p,l⟩|⟨i,j,_,q,l⟩|⟨i,j,p,_,l⟩
 · have := yv (lift drop p);omega
 · have := h u v uv q;omega
 have := yu (lift drop p);omega

theorem within {L : List V} (s : Sym E) (g : Growth E L)
 (sub : ∀ i j, i ∈ L → j ∈ L → E i j → F i j)
 (a : x ∈ L) (b : y ∈ L) : ∃ n, Path F x y n ∧ n < L.length := by
 induction g generalizing x y with
 | root v =>
   simp at a b;subst x;subst y;exact ⟨_,.start trivial,by simp⟩
 | @add u v M _ _ mv e ih =>
   have old := fun i j (mi : i ∈ M) (mj : j ∈ M) =>
     sub i j (List.mem_cons_of_mem _ mi) (List.mem_cons_of_mem _ mj)
   have uv := sub u v (by simp) (List.mem_cons_of_mem _ mv) e
   have vu := sub v u (List.mem_cons_of_mem _ mv) (by simp) (s _ _ e)
   rcases List.mem_cons.mp a with rfl|aa <;> rcases List.mem_cons.mp b with rfl|b
   · exact ⟨_,.start trivial,by simp⟩
   · obtain ⟨i,w,l⟩ := ih old mv b
     exact ⟨_,concat (one uv) w,by simp;omega⟩
   · obtain ⟨i,w,l⟩ := ih old aa mv
     exact ⟨_,.next w vu trivial,by simp;omega⟩
   obtain ⟨i,w,l⟩ := ih old aa b
   exact ⟨_,w,by simp;omega⟩

theorem high (s : Sym E) (h : Long E k) : High E k := by
 intro L g n i j l ni mj ml ij il
 apply byContradiction;intro jl
 have sub (x y) (a : x ∈ L) (b : y ∈ L) (e : E x y) : Cut E i j x y := by
   refine ⟨e,?_⟩
   rintro (⟨rfl,_⟩|⟨_,rfl⟩) <;> contradiction
 obtain ⟨m,w,d⟩ := within s g sub ml mj
 have e : Cut E i j i l := ⟨il,by
   rintro (⟨_,t⟩|⟨_,t⟩)
   · exact jl t.symm
   exact ni (t ▸ ml)⟩
 have := h i j ij (concat (one e) w);omega

variable {vs : List V} {q : Nat}
theorem volume (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (cap : ∀ i, count vs (E i) ≤ q)
 (a : V) (r : Nat) : count vs (ball E a r) ≤ (q+1)^r := by
 induction r with
 | zero =>
   change count vs (fun i => i = a) ≤ _
   rw [single nd (fin a)];simp
 | succ r ih =>
   let P := ball E a r
   let f := fun i j => mark (fun z => P i ∧ E i z) j
   have low : count vs (fun j => ¬ P j ∧ ∃ i, P i ∧ E i j) ≤
       total (fun j => total (fun i => f i j) vs) vs := by
     apply Expansion.compare
     intro j
     unfold mark;split
     · rename_i b;obtain ⟨i,m,e⟩ := b.2
       exact contains (fin i) (fun i => P i ∧ E i j) ⟨m,e⟩
     exact Nat.zero_le _
   rw [← exchangeSum vs vs f] at low
   have hi : total (fun i => total (f i) vs) vs ≤ q*count vs P := by
     unfold count;rw [← scale]
     apply Expansion.compare;intro i
     by_cases m : P i
     · have eq : (fun z => P i ∧ E i z) = E i := by funext z;simp [m]
       change count vs (fun z => P i ∧ E i z) ≤ _
       rw [eq,show mark P i = 1 from if_pos m,Nat.mul_one]
       exact cap i
     exact Nat.le_trans (Nat.le_of_eq (zero (P:=fun z => P i ∧ E i z) vs (fun _ _ b => m b.1))) (Nat.zero_le _)
   rw [layer,Nat.pow_succ,Nat.mul_comm _ (q+1),Nat.succ_mul]
   have z := Nat.mul_le_mul_left q ih
   dsimp only [P] at low hi
   omega

theorem fullCount (l : List V) : count l (fun _ => True) = l.length := by
 unfold count;induction l <;> simp_all [total,mark,Nat.add_comm]

theorem remote (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (cap : ∀ i, count vs (E i) ≤ q)
 (big : 2*(q+1)^k < vs.length) (x y : V) :
 ∃ u, ¬ ball E x k u ∧ ¬ ball E y k u := by
 apply byContradiction;intro no
 have b : count vs (fun _ => True) ≤ count vs (ball E x k) + count vs (ball E y k) := by
   unfold count;rw [← addTotal]
   apply Expansion.compare;intro i
   unfold mark;split <;> split <;> split <;> first | omega | exact False.elim (no ⟨i,by assumption,by assumption⟩)
 rw [fullCount] at b
 have := volume nd fin cap x k
 have := volume nd fin cap y k
 omega

theorem toBall (a : Path E x u n) : ball E x n u := by
 induction a with
 | start => simp [ball]
 | next _ e _ ih => exact Or.inr ⟨_,ih,e⟩

theorem away (h : ¬ ball E x k u) : Far E k x u := by
 intro m p
 apply byContradiction;intro no
 exact h (bigger (toBall p) (by omega))

theorem adjacentFar (h : ¬ ball E x k u) (e : E v u) : Far E k x v := by
 intro m p
 apply byContradiction;intro no
 exact h (bigger (toBall (.next p e trivial)) (by omega))

theorem separated (hk : 3 ≤ k) (h : Far E k x v) : x ≠ v ∧ ¬ E x v := by
 constructor
 · intro eq;subst v;have := h (.start trivial);omega
 intro e;have := h (one e);omega

def Bip (side : V → Bool) (E : V → V → Prop) := ∀ i j, E i j → side i ≠ side j
variable {side : V → Bool}
structure Good (vs : List V) (side : V → Bool) (q k : Nat) (E : V → V → Prop) : Prop where
 sym : Sym E
 bip : Bip side E
 cap : ∀ i, count vs (E i) ≤ q
 long : Long E k

noncomputable def score (vs : List V) (E : V → V → Prop) := total (fun i => count vs (E i)) vs

theorem improve (vs : List V) (q k : Nat) (side : V → Bool)
 (E : V → V → Prop) (h : Good vs side q k E) :
 ∃ F, Good vs side q k F ∧ ∀ G, Good vs side q k G → score vs G ≤ score vs F := by
 by_cases done : ∀ G, Good vs side q k G → score vs G ≤ score vs E
 · exact ⟨E,h,done⟩
 simp only [not_forall,not_imp,Nat.not_le] at done
 obtain ⟨G,a,_b⟩ := done
 have _bound : score vs G ≤ q*vs.length := by
   rw [← fullCount vs];unfold count;rw [← scale]
   apply Expansion.compare
   intro i;simpa [mark] using a.cap i
 exact improve vs q k side G a
termination_by q*vs.length - score vs E
decreasing_by omega

theorem gain (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (s : Sym E) (ab : a ≠ b) (no : ¬ E a b)
 (i : V) : count vs (Add E a b i) = count vs (E i) + mark (fun j => j = a) i + mark (fun j => j = b) i := by
 by_cases ia : i = a
 · subst i
   have e : (fun j => Add E a b a j ∧ j ≠ b) = E a := by
     funext j;by_cases jb : j = b
     · subst j;simp [no]
     simp [Add,Pair,ab,jb]
   have z := remove (P:=Add E a b a) nd (fin b) (.inr (.inl ⟨rfl,rfl⟩))
   rw [e] at z;simp [mark,ab,z]
 by_cases ib : i = b
 · subst i
   have e : (fun j => Add E a b b j ∧ j ≠ a) = E b := by
     funext j;by_cases ja : j = a
     · subst j;simp [show ¬ E b a from fun m => no (s _ _ m)]
     simp [Add,Pair,ia,ja]
   have z := remove (P:=Add E a b b) nd (fin a) (.inr (.inr ⟨rfl,rfl⟩))
   rw [e] at z;simp [mark,ia,z]
 have eq : Add E a b i = E i := by funext j;simp [Add,Pair,ia,ib]
 simp [eq,mark,ia,ib]

theorem loss (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (s : Sym E) (ab : a ≠ b) (e : E a b)
 (i : V) : count vs (E i) = count vs (Cut E a b i) + mark (fun j => j = a) i + mark (fun j => j = b) i := by
 have eq : Add (Cut E a b) a b = E := by
   funext u v;apply propext
   constructor
   · rintro (m|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
     · exact m.1
     · exact e
     exact s _ _ e
   intro m
   by_cases z : Pair a b u v
   · exact .inr z
   exact .inl ⟨m,z⟩
 have g := gain nd fin (cutSym (a:=a) (b:=b) s) ab (fun m => m.2 (.inl ⟨rfl,rfl⟩)) i
 rw [eq] at g;exact g

theorem notBetter (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (h : Good vs side q k E)
 (opt : ∀ G, Good vs side q k G → score vs G ≤ score vs E)
 (sym : Sym F) (bip : Bip side F) (l : Long F k)
 (xy : x ≠ y) (dx : count vs (E x) < q) (dy : count vs (E y) < q)
 (diff : ∀ i, count vs (F i) = count vs (E i) + mark (fun j => j = x) i + mark (fun j => j = y) i) : False := by
 have cap (i) : count vs (F i) ≤ q := by
   rw [diff]
   by_cases ix : i = x
   · subst i;simp [mark,xy];omega
   by_cases iy : i = y
   · subst i;simp [mark,ix];omega
   simpa [mark,ix,iy] using h.cap i
 have z := opt F ⟨sym,bip,cap,l⟩
 unfold score at z
 rw [funext diff,addTotal,addTotal] at z
 have a := single nd (fin x)
 have b := single nd (fin y)
 unfold count at a b
 omega

theorem addBip (h : Bip side E) (ne : side x ≠ side y) : Bip side (Add E x y) := by
 intro i j
 rintro (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
 · exact h _ _ e
 · exact ne
 exact Ne.symm ne

theorem switchGain (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (h : Good vs side q k E)
 (opt : ∀ G, Good vs side q k G → score vs G ≤ score vs E)
 (hk : 3 ≤ k) (dx : count vs (E x) < q) (dy : count vs (E y) < q)
 (xy : side x ≠ side y) (uv : E u v) (xu : side x ≠ side u) (yv : side y ≠ side v)
 (a : Far E k x u) (b : Far E k y u) (c : Far E k y v) : False := by
 have eu := (separated hk a)
 have ev := (separated hk c)
 have cut : Bip side (Cut E u v) := fun i j e => h.bip i j e.1
 have xny : x ≠ y := fun eq => xy (congrArg side eq)
 apply notBetter nd fin h opt (addSym (addSym (cutSym h.sym)))
   (addBip (addBip cut xu) yv) (switching h.sym h.long uv a b c) xny dx dy
 intro i
 have first : ¬ Cut E u v x u := fun e => eu.2 e.1
 have second : ¬ Add (Cut E u v) x u y v := by
   rintro (e|⟨l,_⟩|⟨l,_⟩)
   · exact ev.2 e.1
   · exact xny l.symm
   exact (separated hk b).1 l
 have ne : u ≠ v := fun eq => h.bip u v uv (congrArg side eq)
 have l := loss nd fin h.sym ne uv i
 rw [gain nd fin (addSym (cutSym h.sym)) ev.1 second,gain nd fin (cutSym h.sym) eu.1 first]
 omega

theorem saturated (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (h : Good vs side q k E)
 (opt : ∀ G, Good vs side q k G → score vs G ≤ score vs E)
 (hk : 3 ≤ k) (big : 2*(q+1)^k < vs.length)
 (dx : count vs (E x) < q) (dy : count vs (E y) < q)
 (xy : side x ≠ side y) : False := by
 obtain ⟨u,a,b⟩ := remote nd fin h.cap big x y
 have full : q ≤ count vs (E u) := by
   apply byContradiction;intro no
   have du : count vs (E u) < q := by omega
   have impossible (z) (d : count vs (E z) < q) (f : Far E k z u) (e : side z ≠ side u) : False := by
     obtain ⟨ne,n⟩ := separated hk f
     exact notBetter nd fin h opt (addSym h.sym) (addBip h.bip e) (addLong h.sym h.long f)
       ne d du (gain nd fin h.sym ne n)
   by_cases e : side x = side u
   · exact impossible y dy (away b) (fun l => xy (e.trans l.symm))
   exact impossible x dx (away a) e
 have someV : ∃ v, E u v := by
   apply byContradiction;intro no
   have := zero (P:=E u) vs (fun i _ m => no ⟨i,m⟩);omega
 obtain ⟨v,uv⟩ := someV
 have op := h.bip _ _ uv
 by_cases e : side x = side u
 · exact switchGain nd fin h opt hk dx dy xy (h.sym _ _ uv) (e.symm ▸ op : side x ≠ side v)
     (fun l => xy (e.trans l.symm)) (adjacentFar a (h.sym _ _ uv)) (adjacentFar b (h.sym _ _ uv)) (away b)
 have yv : side y ≠ side v := by
   cases hx : side x <;> cases hy : side y <;> cases hu : side u <;> simp_all
 exact switchGain nd fin h opt hk dx dy xy uv e yv (away a) (away b) (adjacentFar b (h.sym _ _ uv))

noncomputable def mass (vs : List V) (E : V → V → Prop) (side : V → Bool) (t : Bool) :=
 total (fun i => if side i = t then count vs (E i) else 0) vs

theorem balanced (s : Sym E) (b : Bip side E) (t : Bool) :
 mass vs E side t = mass vs E side (!t) := by
 let f := fun i j => mark (fun z => side i = t ∧ E i z) j
 have row (l : List V) (i) :
     total (f i) l = if side i = t then count l (E i) else 0 := by
   by_cases e : side i = t
   · simp [f,e,count]
   rw [if_neg e]
   exact zero (P:=fun z => side i = t ∧ E i z) l (fun _ _ m => e m.1)
 have col (l : List V) (i) :
     total (fun j => f j i) l = if side i = (!t) then count l (E i) else 0 := by
   have eq : (fun j => f j i) = mark (fun z => side i = (!t) ∧ E i z) := by
     funext j
     have e : (side j = t ∧ E j i) ↔ (side i = (!t) ∧ E i j) := by
       have h := s i j
       have g := s j i
       by_cases a : E i j
       · have n := b i j a
         cases t <;> cases l : side i <;> cases p : side j <;> simp_all
       simp [a,show ¬ E j i from fun m => a (g m)]
     simp only [f,mark,e];split <;> rfl
   rw [eq]
   by_cases e : side i = (!t)
   · simp [e,count]
   rw [if_neg e]
   exact zero l (fun _ _ m => e m.1)
 unfold mass
 rw [← funext (row vs),← funext (col vs)]
 exact exchangeSum vs vs f

theorem deficit (h : Good vs side q k E) (t : Bool) :
 mass vs E side t + total (fun i => if side i = t then q-count vs (E i) else 0) vs =
 q * count vs (fun i => side i = t) := by
 unfold mass count;rw [← addTotal,← scale]
 congr 1;funext i
 have a := h.cap i
 unfold count at a
 by_cases e : side i = t <;> simp [mark,e] <;> omega

theorem regular (nd : vs.Nodup) (fin : ∀ i, i ∈ vs)
 (bal : ∀ t, count vs (fun i => side i = t) = count vs (fun i => side i = (!t)))
 (hk : 3 ≤ k) (big : 2*(q+1)^k < vs.length) :
 ∃ E, Good vs side q k E ∧ ∀ i, count vs (E i) = q := by
 have empty : Good vs side q k (fun _ _ => False) :=
   ⟨fun _ _ e => e.elim,fun _ _ e => e.elim,fun _ => Nat.le_trans
     (Nat.le_of_eq (zero vs (fun _ _ b => b))) (Nat.zero_le _),fun _ _ e => e.elim⟩
 obtain ⟨E,h,opt⟩ := improve vs q k side _ empty
 refine ⟨E,h,?_⟩
 intro x
 have a := h.cap x
 apply byContradiction;intro no
 have dx : count vs (E x) < q := by omega
 let t := side x
 have lo := deficit h t
 have hi := deficit h (!t)
 rw [bal t,balanced h.sym h.bip t] at lo
 have aux (l : List V) : total (fun i => if side i = (!t) then q-count vs (E i) else 0) l = 0 := by
   induction l with
   | nil => rfl
   | cons i l ih =>
     rw [total,ih,Nat.add_zero]
     split
     · rename_i e
       have n : side x ≠ side i := by rw [e];change t ≠ (!t);cases t <;> decide
       have nlt : ¬ count vs (E i) < q := fun d => saturated nd fin h opt hk big dx d n
       omega
     rfl
 rw [aux] at hi
 have pos : count vs (fun i => i = x) ≤ total (fun i => if side i = t then q-count vs (E i) else 0) vs := by
   apply Expansion.compare;intro i
   by_cases e : i = x
   · subst i;simp [mark,t];omega
   simp [mark,e]
 rw [single nd (fin x)] at pos
 omega
end Switch
