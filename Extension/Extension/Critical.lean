import Partial
import Girth
namespace Critical
open Classical Girth
-- Minimal failure and connectivity adapted from Projection/Width.
variable {V C : Type} {E : V → V → Prop} {F : V → Prop} {L : V → C → Prop}
def Colors (E : V → V → Prop) (L : V → C → Prop) (S : V → Prop) (g : V → C) :=
 (∀ u, S u → L u (g u)) ∧ ∀ u v, S u → S v → E u v → g u ≠ g v
structure Crit (E : V → V → Prop) (F : V → Prop) (L : V → C → Prop) : Prop where
 bad : ¬ ∃ g, Colors E L F g
 del : ∀ x, F x → ∃ g, Colors E L (fun v => F v ∧ v ≠ x) g
inductive Walk (E : V → V → Prop) (F : V → Prop) (x : V) : V → Prop where
 | refl : F x → Walk E F x x
 | edge {y z} : Walk E F x y → E y z → F z → Walk E F x z
def Conn (E : V → V → Prop) (F : V → Prop) := ∀ x y, F x → F y → Walk E F x y
theorem conn (sym : ∀ x y, E x y → E y x) (h : Crit E F L) : Conn E F := by
 intro x y fx fy
 apply Classical.byContradiction;intro no
 obtain ⟨g,a,b⟩ := h.del x fx
 obtain ⟨k,c,d⟩ := h.del y fy
 let R := Walk E F x
 have x0 : R x := .refl fx
 have nx (u) (n : ¬ R u) : u ≠ x := fun t => n (t.symm ▸ x0)
 have ny (u) (p : R u) : u ≠ y := fun t => no (t ▸ p)
 apply h.bad
 refine ⟨fun u => if R u then k u else g u,?_,?_⟩
 · intro u f; dsimp only; split
   · exact c u ⟨f,ny u (by assumption)⟩
   exact a u ⟨f,nx u (by assumption)⟩
 intro u v fu fv e
 by_cases p : R u
 · have q : R v := .edge p e fv
   simpa only [if_pos p,if_pos q] using d u v ⟨fu,ny u p⟩ ⟨fv,ny v q⟩ e
 have q : ¬ R v := fun t => p (.edge t (sym _ _ e) fu)
 simp only [if_neg p,if_neg q];exact b u v ⟨fu,nx u p⟩ ⟨fv,nx v q⟩ e
theorem shrink (vs : List V) (R D : V → Prop)
 (sub : ∀ x, R x → D x) (x : V) (m : x ∈ vs) (d : D x) (r : ¬ R x) :
 (vs.filter (fun v => decide (R v))).length < (vs.filter (fun v => decide (D v))).length := by
 have h := (List.length_filter_lt_length_iff_exists (p:=fun v => decide (R v))
   (vs.filter (fun v => decide (D v)))).mpr ⟨x,List.mem_filter.mpr ⟨m,decide_eq_true d⟩,by simp [r]⟩
 rw [List.filter_filter] at h
 have eq : (fun a => decide (decide (R a) = true ∧ decide (D a) = true)) = (fun a => decide (R a)) := by
   funext a; by_cases b : R a
   · simp [b,sub a b]
   simp [b]
 rw [eq] at h;exact h
theorem extract (vs : List V) (fin : ∀ v,v ∈ vs) (F : V → Prop)
 (bad : ¬ ∃ g, Colors E L F g) : ∃ D, (∀ x, D x → F x) ∧ Crit E D L := by
 by_cases h : ∀ x, F x → ∃ g, Colors E L (fun v => F v ∧ v ≠ x) g
 · exact ⟨F,fun _ p => p,bad,h⟩
 obtain ⟨x,_f,n⟩ : ∃ x, F x ∧ ¬ ∃ g, Colors E L (fun v => F v ∧ v ≠ x) g := by
   apply Classical.byContradiction;intro no
   exact h (fun x p => Classical.byContradiction fun ne => no ⟨x,p,ne⟩)
 obtain ⟨D,s,t⟩ := extract vs fin _ n
 exact ⟨D,fun i p => (s i p).1,t⟩
termination_by (vs.filter (fun v => decide (F v))).length
decreasing_by exact shrink vs _ F (fun _ t => t.1) x (fin x) _f (fun t => t.2 rfl)
variable {q : Nat} {T : List V} {c f : V → Fin q} {D : V → Prop} {x y : V}
structure Core (E : V → V → Prop) (T : List V) (c : V → Fin q) (D : V → Prop) : Prop where
 sym : ∀ u v, E u v → E v u
 loop : ∀ u, ¬ E u u
 size : ∀ u, ∃ idx : V → Fin q, Partial.Small (E u) idx
 apart : ∀ u, D u → ¬ Rim E T u
 crit : Crit E D (Allowed E T c)
theorem obtainCore (vs : List V) (fin : ∀ v, v ∈ vs)
 (sym : ∀ u v, E u v → E v u) (loop : ∀ u, ¬ E u u)
 (size : ∀ u, ∃ idx : V → Fin q, Partial.Small (E u) idx)
 (bad : ¬ Lists E T c) : ∃ D, Core E T c D ∧ (∀ u, D u → Far E T u) ∧ Conn E D ∧ ∃ x, D x := by
 obtain ⟨D,sub,k⟩ := extract (E:=E) (L:=Allowed E T c) vs fin (Far E T) bad
 refine ⟨D,⟨sym,loop,size,fun i d => (sub i d).2,k⟩,sub,conn sym k,?_⟩
 apply byContradiction; intro no
 exact k.bad ⟨c,fun u a => False.elim (no ⟨u,a⟩),fun u _ a => False.elim (no ⟨u,a⟩)⟩

def Hole (E : V → V → Prop) (T : List V) (c : V → Fin q) (D : V → Prop)
 (x : V) (f : V → Fin q) :=
 Colors E (Allowed E T c) (fun v => D v ∧ v ≠ x) f ∧ ∀ u, Rim E T u → f u = c u

theorem start (k : Core E T c D) (a : D x) : ∃ f, Hole E T c D x f := by
 obtain ⟨p,b,d⟩ := k.crit.del x a
 refine ⟨fun u => if Rim E T u then c u else p u,⟨?_,?_⟩,fun _ h => if_pos h⟩
 · intro u hu
   simp only [if_neg (k.apart u hu.1)];exact b u hu
 intro u v hu hv
 simp only [if_neg (k.apart u hu.1),if_neg (k.apart v hv.1)];exact d u v hu hv

theorem cover (k : Core E T c D) (h : Hole E T c D x f) (i : Fin q) :
 ∃ u, E x u ∧ (D u ∨ Rim E T u) ∧ f u = i := by
 apply byContradiction; intro no
 have diff (u) (e : E x u) (b : D u ∨ Rim E T u) : i ≠ f u :=
   fun eq => no ⟨u,e,b,eq.symm⟩
 apply k.crit.bad
 refine ⟨fun u => if u = x then i else f u,?_,?_⟩
 · intro u a
   dsimp only; split
   · subst u;intro v r e;rw [← h.2 v r];exact diff v e (.inr r)
   exact h.1.1 u ⟨a,by assumption⟩
 intro u v a b e
 dsimp only;split <;> split
 · subst u;subst v;exact False.elim (k.loop x e)
 · subst u;exact diff v e (.inl b)
 · subst v;exact Ne.symm (diff u (k.sym _ _ e) (.inl a))
 exact h.1.2 u v ⟨a,by assumption⟩ ⟨b,by assumption⟩ e

theorem distinct (k : Core E T c D) (h : Hole E T c D x f) :
 ∀ u v, E x u → E x v → f u = f v → u = v := by
 obtain ⟨idx,b⟩ := k.size x
 apply Partial.unique b f
 intro i
 obtain ⟨u,e,_,eq⟩ := cover k h i
 exact ⟨u,e,eq⟩

theorem closed (k : Core E T c D) (a : D x) (e : E x y) : D y ∨ Rim E T y := by
 obtain ⟨p,h⟩ := start k a
 obtain ⟨u,d,b,eq⟩ := cover k h (p y)
 exact distinct k h u y d e eq ▸ b

noncomputable def move (f : V → Fin q) (x y : V) := fun u => if u = x then f y else f u
theorem slide (k : Core E T c D) (a : D x) (b : D y) (e : E x y)
 (h : Hole E T c D x f) : Hole E T c D y (move f x y) := by
 refine ⟨⟨?_,?_⟩,?_⟩
 · intro u hu
   unfold move;split
   · subst u;intro v r d
     rw [← h.2 v r]
     exact fun eq => (k.apart y b) (distinct k h y v e d eq ▸ r)
   exact h.1.1 u ⟨hu.1,by assumption⟩
 · intro u v hu hv d
   unfold move;split <;> split
   · subst u;subst v;exact False.elim (k.loop x d)
   · subst u;exact fun eq => hv.2 (distinct k h v y d e eq.symm)
   · subst v;exact fun eq => hu.2 (distinct k h u y (k.sym _ _ d) e eq)
   exact h.1.2 u v ⟨hu.1,by assumption⟩ ⟨hv.1,by assumption⟩ d
 intro u r
 have ne : u ≠ x := fun eq => (k.apart x a) (eq ▸ r)
 exact (if_neg ne).trans (h.2 u r)

theorem travel {R : V → Prop} (k : Core E T c D) (sub : ∀ u, R u → D u)
 (w : Walk E R x y) (h : Hole E T c D x f) :
 ∃ p, Hole E T c D y p ∧ ∀ u, ¬ R u → p u = f u := by
 have dest {v} (s : Walk E R x v) : R v := by cases s <;> assumption
 induction w with
 | refl => exact ⟨f,h,fun _ _ => rfl⟩
 | @edge u v path e rv ih =>
   obtain ⟨p,hp,fix⟩ := ih
   refine ⟨_,slide k (sub _ (dest path)) (sub _ rv) e hp,?_⟩
   intro z nz
   have ne : z ≠ u := fun eq => nz (eq.symm ▸ dest path)
   exact (if_neg ne).trans (fix z nz)

-- An interior route between two neighbors swaps their colors at the hole.
theorem exchange {a b u v : V} {R : V → Prop} (k : Core E T c D)
 (dx : D x) (da : D a) (db : D b) (xa : E x a) (xb : E x b) (ab : a ≠ b)
 (inside : ∀ z, R z → D z ∧ z ≠ x ∧ ¬ E x z)
 (ru : R u) (rv : R v) (au : E a u) (bv : E b v) (w : Walk E R u v)
 (h : Hole E T c D x f) :
 f u = f b ∧ ∃ p, Hole E T c D x p ∧ p a = f b ∧ p b = f a ∧
   ∀ z, ¬ R z → z ≠ x → z ≠ a → z ≠ b → p z = f z := by
 have ax : a ≠ x := by intro eq;subst a;exact k.loop x xa
 have na : ¬ R a := fun r => (inside _ r).2.2 xa
 have nx : ¬ R x := fun r => (inside _ r).2.1 rfl
 have h1 := slide k dx da xa h
 have h2 := slide k da (inside _ ru).1 au h1
 obtain ⟨g,hg,fix⟩ := travel k (fun z r => (inside z r).1) w h2
 have h3 := slide k (inside _ rv).1 db (k.sym _ _ bv) hg
 have h4 := slide k db dx (k.sym _ _ xb) h3
 let p := move (move g v b) b x
 have keep (z) (nr : ¬ R z) (zx : z ≠ x) (za : z ≠ a) (zb : z ≠ b) : p z = f z := by
   have zv : z ≠ v := fun eq => nr (eq.symm ▸ rv)
   simp only [p,move,if_neg zb,if_neg zv,fix z nr,if_neg za,if_neg zx]
 have pa : p a = f u := by
   have av : a ≠ v := fun eq => na (eq.symm ▸ rv)
   simp [p,move,ab,av,fix a na,(inside _ ru).2.1]
 have pb : p b = f a := by
   simp [p,move,Ne.symm (inside _ rv).2.1,fix x nx,Ne.symm ax]
 obtain ⟨z,e,_,eq⟩ := cover k h4 (f b)
 change p z = f b at eq
 have za : z = a := by
   apply byContradiction;intro no
   have zb : z ≠ b := by
     intro t;subst z;exact ab (distinct k h a b xa xb (pb.symm.trans eq))
   have zx : z ≠ x := by intro t;subst z;exact k.loop x e
   have nr : ¬ R z := fun r => (inside _ r).2.2 e
   exact zb (distinct k h z b e xb ((keep z nr zx no zb).symm.trans eq))
 subst z
 exact ⟨pa.symm.trans eq,p,h4,eq,pb,keep⟩

def Interior (E : V → V → Prop) (D : V → Prop) (x z : V) :=
 D z ∧ z ≠ x ∧ ¬ E x z
def Link (E : V → V → Prop) (D : V → Prop) (x a b : V) :=
 ∃ u v, Interior E D x u ∧ Interior E D x v ∧ E a u ∧ E b v ∧ Walk E (Interior E D x) u v

theorem append {R : V → Prop} {z : V} (s : Walk E R x y) (t : Walk E R y z) :
 Walk E R x z := by
 induction t with
 | refl => exact s
 | edge _ e r ih => exact .edge ih e r

theorem matching {a b d : V} (k : Core E T c D) (dx : D x) (da : D a) (db : D b)
 (dd : D d) (xa : E x a) (xb : E x b) (xd : E x d) (ab : a ≠ b) (ad : a ≠ d)
 (s : Link E D x a b) (t : Link E D x a d) : b = d := by
 obtain ⟨f,h⟩ := start k dx
 obtain ⟨u,v,iu,iv,au,bv,w⟩ := s
 obtain ⟨j,l,ij,il,aj,dl,r⟩ := t
 let I := Interior E D x
 let R := Walk E I u
 have sub (z) (p : R z) : I z := by cases p <;> assumption
 have path : Walk E R u v := by
   clear bv iv
   induction w with
   | refl => exact .refl (.refl iu)
   | edge path e m ih => exact .edge ih e (.edge path e m)
 obtain ⟨fu,p,hp,pa,_,keep⟩ := exchange k dx da db xa xb ab sub (.refl iu) w au bv path h
 by_cases reach : R j
 · have eq := (exchange k dx da dd xa xd ad (R:=I) (fun _ z => z) iu il au dl
     (append reach r) h).1
   exact distinct k h b d xb xd (fu.symm.trans eq)
 -- Use the route from d toward a to detect the changed color at a.
 have rev : Walk E I l j := by
   clear dl il
   induction r with
   | refl => exact .refl ij
   | edge path e m ih => exact append (.edge (.refl m) (k.sym _ _ e)
       (by cases path <;> assumption)) ih
 have nl : ¬ R l := fun rl => reach (append rl rev)
 have eq (g) (hg : Hole E T c D x g) : g l = g a :=
   (exchange k dx dd da xd xa (Ne.symm ad) (R:=I) (fun _ z => z) il ij dl aj rev hg).1
 have la : l ≠ a := fun e => il.2.2 (e.symm ▸ xa)
 have lb : l ≠ b := fun e => il.2.2 (e.symm ▸ xb)
 have same := (eq f h).symm.trans ((keep l nl il.2.1 la lb).symm.trans ((eq p hp).trans pa))
 exact False.elim (ab (distinct k h a b xa xb same))

theorem reverseWalk {R : V → Prop} (sym : ∀ u v, E u v → E v u)
 (s : Walk E R x y) : Walk E R y x := by
 induction s with
 | refl a => exact .refl a
 | edge path e m ih => exact append (.edge (.refl m) (sym _ _ e)
     (by cases path <;> assumption)) ih

theorem linked {a b : V} (k : Core E T c D) (dx : D x) (da : D a)
 (xa : E x a) (xb : E x b) (ab : a ≠ b)
 (tri : ∀ i j, D i → D j → E x i → E x j → ¬ E i j)
 (w : Walk E (fun z => D z ∧ z ≠ x) a b) : Link E D x a b := by
 let I := Interior E D x
 let good := fun z => D z ∧ E x z ∧ (z = a ∨ Link E D x a z)
 have claim {y} (s : Walk E (fun z => D z ∧ z ≠ x) a y) :
     good y ∨ ∃ i u, good i ∧ I u ∧ E i u ∧ Walk E I u y := by
   induction s with
   | refl => exact .inl ⟨da,xa,.inl rfl⟩
   | @edge z v _ e m ih =>
     rcases ih with g|⟨i,u,gi,iu,eu,r⟩
     · have iv : I v := ⟨m.1,m.2,fun xv => tri z v g.1 m.1 g.2.1 xv e⟩
       exact .inr ⟨z,v,g,iv,e,.refl iv⟩
     by_cases xv : E x v
     · left
       refine ⟨m.1,xv,?_⟩
       have iz : I z := by cases r <;> assumption
       have link : Link E D x i v := ⟨u,z,iu,iz,eu,k.sym _ _ e,r⟩
       rcases gi.2.2 with eq|prev
       · exact .inr (eq ▸ link)
       by_cases vi : v = i
       · exact .inr (vi.symm ▸ prev)
       by_cases ai : a = i
       · exact .inr (ai.symm ▸ link)
       obtain ⟨j,l,ij,il,aj,bl,p⟩ := prev
       have back : Link E D x i a := ⟨l,j,il,ij,bl,aj,reverseWalk k.sym p⟩
       exact .inl (matching k dx gi.1 m.1 da gi.2.1 xv xa (Ne.symm vi) (Ne.symm ai) link back)
     exact .inr ⟨i,u,gi,iu,eu,.edge r e ⟨m.1,m.2,xv⟩⟩
 rcases claim w with g|⟨_,_,_,_,_,p⟩
 · exact g.2.2.resolve_left (Ne.symm ab)
 have ib : I b := by cases p <;> assumption
 exact False.elim (ib.2.2 xb)

theorem reachOrder {L : List V} (sym : ∀ i j, E i j → E j i)
 (t : Growth E L) (s : ∀ i, i ∈ L → F i) :
 ∃ r, r ∈ L ∧ ∀ i, i ∈ L → Walk E F r i := by
 induction t with
 | root v =>
   refine ⟨v,by simp,?_⟩
   intro i m; simp at m;subst i;exact .refl (s v (by simp))
 | @add u v M _ _ mv e ih =>
   obtain ⟨r,m,p⟩ := ih (fun i z => s i (List.mem_cons_of_mem _ z))
   refine ⟨r,List.mem_cons_of_mem _ m,?_⟩
   intro i mi
   rcases List.mem_cons.mp mi with eq|b
   · subst i;exact .edge (p v mv) (sym _ _ e) (s u (by simp))
   exact p i b

theorem noncut (vs : List V) (fin : ∀ v, v ∈ vs) (sym : ∀ i j, E i j → E j i)
 (co : Conn E D) (ne : ∃ v, D v) : ∃ x, D x ∧ Conn E (fun u => D u ∧ u ≠ x) := by
 obtain ⟨z,dz⟩ := ne
 let S := vs.filter (fun u => decide (D u))
 have spec (v) : v ∈ S ↔ D v := by simp [S,fin v]
 obtain ⟨M,t,sub,cut⟩ := component S (Growth.root (E:=E) z) (by
   intro i m;simp at m;subst i;exact (spec z).mpr dz)
 have s (i) (m : i ∈ M) := (spec i).mp (sub m)
 obtain ⟨r,mr,_⟩ := reachOrder sym t s
 have all (i) (d : D i) : i ∈ M := by
   have w := co r i (s r mr) d
   clear d
   induction w with
   | refl => exact mr
   | @edge u v _ e b ih =>
     exact byContradiction fun nv => cut v ⟨nv,u,ih,sym _ _ e⟩ ((spec v).mpr b)
 cases t with
 | root v =>
   refine ⟨v,s v (by simp),?_⟩
   intro i j a _
   exact False.elim (a.2 (List.mem_singleton.mp (all i a.1)))
 | @add v u L t nv _ _ =>
   refine ⟨v,s v (by simp),?_⟩
   have rest (i) (m : i ∈ L) : D i ∧ i ≠ v :=
     ⟨s i (List.mem_cons_of_mem _ m),fun eq => nv (eq ▸ m)⟩
   obtain ⟨_,_,p⟩ := reachOrder sym t rest
   intro i j a b
   exact append (reverseWalk sym (p i ((List.mem_cons.mp (all i a.1)).resolve_left a.2)))
     (p j ((List.mem_cons.mp (all j b.1)).resolve_left b.2))

theorem noThree {g : Nat} (h : High E g) (hg : 3 < g) (k : Core E T c D)
 (dx : D x) (co : Conn E (fun u => D u ∧ u ≠ x))
 {a b d} (da : D a) (db : D b) (dd : D d) (xa : E x a) (xb : E x b) (xd : E x d)
 (ab : a ≠ b) (ad : a ≠ d) : b = d := by
 have ne {i} (e : E x i) : i ≠ x := by intro eq;subst i;exact k.loop x e
 have tri (i j) (ei : E x i) (ej : E x j) (ij : E i j) : False := by
   apply independent h (.root x) (by simpa using hg)
     ⟨by simp [ne ei],x,by simp,k.sym _ _ ei⟩
     ⟨by simp [ne ej],x,by simp,k.sym _ _ ej⟩ ij
   intro eq;subst j;exact k.loop i ij
 exact matching k dx da db dd xa xb xd ab ad
   (linked k dx da xa xb ab (fun i j _ _ => tri i j) (co a b ⟨da,ne xa⟩ ⟨db,ne xb⟩))
   (linked k dx da xa xd ad (fun i j _ _ => tri i j) (co a d ⟨da,ne xa⟩ ⟨dd,ne xd⟩))

theorem fourLists {g : Nat} (vs : List V) (fin : ∀ v, v ∈ vs)
 (sym : ∀ i j, E i j → E j i) (loop : ∀ i, ¬ E i i)
 (size : ∀ i, ∃ idx : V → Fin q, Partial.Small (E i) idx)
 (hq : 4 ≤ q) (h : High E g) (t : Growth E T) (n : T.length + 3 < g)
 (c : V → Fin q) : Lists E T c := by
 apply byContradiction;intro bad
 obtain ⟨D,k,far,connD,ne⟩ := obtainCore vs fin sym loop size bad
 obtain ⟨r,dr,co⟩ := noncut vs fin sym connD ne
 obtain ⟨p,hp⟩ := start k dr
 let u := fun i => choose (cover k hp i)
 have info (i) : E r (u i) ∧ (D (u i) ∨ Rim E T (u i)) ∧ p (u i) = i :=
   choose_spec (cover k hp i)
 have inj {i j} (e : u i = u j) : i = j :=
   (info i).2.2.symm.trans ((congrArg p e).trans (info j).2.2)
 have force {i j} (no : ¬ D (u i)) (ij : i ≠ j) : D (u j) := by
   apply byContradiction;intro nj
   exact ij (inj (uniqueContact h t n sym (far r dr) ((info i).2.1.resolve_left no)
     ((info j).2.1.resolve_left nj) (info i).1 (info j).1))
 have triple {i j l} (a : D (u i)) (b : D (u j)) (d : D (u l))
     (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) : False :=
   jl (inj (noThree h (by omega) k dr co a b d (info i).1 (info j).1 (info l).1
     (fun e => ij (inj e)) (fun e => il (inj e))))
 let A : Fin q := ⟨0,by omega⟩
 let B : Fin q := ⟨1,by omega⟩
 let C : Fin q := ⟨2,by omega⟩
 let Z : Fin q := ⟨3,by omega⟩
 by_cases a : D (u A)
 · by_cases b : D (u B)
   · by_cases d : D (u C)
     · exact triple a b d (by simp [A,B]) (by simp [A,C]) (by simp [B,C])
     exact triple a b (force (j:=Z) d (by simp [C,Z])) (by simp [A,B]) (by simp [A,Z]) (by simp [B,Z])
   exact triple a (force (j:=C) b (by simp [B,C])) (force (j:=Z) b (by simp [B,Z]))
     (by simp [A,C]) (by simp [A,Z]) (by simp [C,Z])
 exact triple (force (j:=B) a (by simp [A,B])) (force (j:=C) a (by simp [A,C]))
   (force (j:=Z) a (by simp [A,Z])) (by simp [B,C]) (by simp [B,Z]) (by simp [C,Z])

theorem fourObstruction {g : Nat} (vs : List V) (fin : ∀ v, v ∈ vs)
 (sym : ∀ i j, E i j → E j i) (loop : ∀ i, ¬ E i i)
 (size : ∀ i, ∃ idx : V → Fin q, Partial.Small (E i) idx)
 (reg : ∀ i, ∃ p : V → Fin q, ∀ a, ∃ y, E i y ∧ p y = a)
 (hq : 4 ≤ q) (h : High E g) (S : List V) (ne : ∃ x, x ∈ S) (n : S.length + 3 < g) :
 ∃ d : V → Fin q, Outside E S d ∧ ¬ ∃ f, Proper E f ∧ ∀ x, x ∉ S → f x = d x := by
 apply reduction h sym loop reg _ S ne n
 intro T t b c _
 exact (glue h sym loop t b c).mp (fourLists vs fin sym loop size hq h t b c)
end Critical
