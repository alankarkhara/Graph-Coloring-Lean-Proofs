import Cubic
namespace Pieces
open Classical Critical Girth
variable {V : Type} {q : Nat} {E : V → V → Prop} {D : V → Prop}
 {T : List V} {c : V → Fin q} {x a b u : V}

theorem different (k : Core E T c D) (e : E x a) : x ≠ a := by
 intro eq;subst a;exact k.loop x e

-- In a deletion coloring, traversing a triangle interchanges its two colors.
theorem swapPair (k : Core E T c D) (dx : D x) (da : D a) (db : D b)
 (xa : E x a) (xb : E x b) (ab : E a b) {f} (h : Hole E T c D x f) :
 ∃ p, Hole E T c D x p ∧ p a = f b ∧
    ∀ v, Interior E D x v → p v = f v := by
 have h1 := slide k dx da xa h
 have h2 := slide k da db ab h1
 have h3 := slide k db dx (k.sym _ _ xb) h2
 refine ⟨_,h3,?_,?_⟩
 · simp [move,different k ab,Ne.symm (different k xb)]
 intro v iv
 have va : v ≠ a := fun t => iv.2.2 (t.symm ▸ xa)
 have vb : v ≠ b := fun t => iv.2.2 (t.symm ▸ xb)
 simp [move,va,vb,iv.2.1]

theorem approach (k : Core E T c D) (dx : D x) (xa : E x a)
 (free : Cubic.Free E D a) (iu : Interior E D x u) :
 ∃ j v, D j ∧ E x j ∧ j ≠ a ∧ Interior E D x v ∧ E j v ∧ Walk E (Interior E D x) v u := by
 let I := Interior E D x
 have run {z} (w : Walk E (fun y => D y ∧ y ≠ a) x z) :
     I z → ∃ j v, D j ∧ E x j ∧ j ≠ a ∧ I v ∧ E j v ∧ Walk E I v z := by
   induction w with
   | refl => exact fun m => False.elim (m.2.1 rfl)
   | @edge y z p yz _ ih =>
     intro iz
     have old : D y ∧ y ≠ a := by cases p <;> assumption
     by_cases xy : E x y
     · exact ⟨y,z,old.1,xy,old.2,iz,yz,.refl iz⟩
     have yx : y ≠ x := fun e => iz.2.2 (e ▸ yz)
     obtain ⟨j,v,dj,xj,ja,iv,jv,r⟩ := ih ⟨old.1,yx,xy⟩
     exact ⟨j,v,dj,xj,ja,iv,jv,.edge r yz iz⟩
 exact run (free x u ⟨dx,different k xa⟩ ⟨iu.1,fun e => iu.2.2 (e.symm ▸ xa)⟩) iu

theorem noExit (k : Core E T c D) (dx : D x) (da : D a) (db : D b)
 (xa : E x a) (xb : E x b) (ab : E a b) (free : Cubic.Free E D a)
 (du : D u) (au : E a u) (ux : u ≠ x) : E x u := by
 apply byContradiction;intro no
 have iu : Interior E D x u := ⟨du,ux,no⟩
 obtain ⟨j,v,dj,xj,ja,iv,jv,w⟩ := approach k dx xa free iu
 obtain ⟨f,h⟩ := start k dx
 obtain ⟨p,hp,pa,fix⟩ := swapPair k dx da db xa xb ab h
 have force (g) (hg : Hole E T c D x g) : g v = g a :=
   (exchange k dx dj da xj xa ja (R:=Interior E D x) (fun _ r => r) iv iu jv au w hg).1
 have eq := (force f h).symm.trans ((fix v iv).symm.trans ((force p hp).trans pa))
 exact different k ab (distinct k h a b xa xb eq)

def Robust (E : V → V → Prop) (D : V → Prop) :=
 Conn E D ∧ ∀ v, D v → Cubic.Free E D v

def Complete (E : V → V → Prop) (D : V → Prop) :=
 ∀ i j, D i → D j → i ≠ j → E i j

def Thin (E : V → V → Prop) (D : V → Prop) :=
 ∀ x a b d, D x → D a → D b → D d → E x a → E x b → E x d →
   a ≠ b → a ≠ d → b = d

theorem universal (k : Core E T c D) (ro : Robust E D)
 (dx : D x) (da : D a) (db : D b) (xa : E x a) (xb : E x b) (ab : E a b)
 (du : D u) (ux : u ≠ x) : E x u := by
 have w := ro.2 x dx a u ⟨da,Ne.symm (different k xa)⟩ ⟨du,ux⟩
 have reach {v} (p : Walk E (fun z => D z ∧ z ≠ x) a v) :
     E x v ∧ ∃ y, D y ∧ E x y ∧ E v y := by
   induction p with
   | refl => exact ⟨xa,b,db,xb,ab⟩
   | @edge z v path e m ih =>
     have dz : D z := by cases path with
       | refl r => exact r.1
       | edge _ _ r => exact r.1
     obtain ⟨xz,y,dy,xy,zy⟩ := ih
     exact ⟨noExit k dx dz dy xz xy zy (ro.2 z dz) m.1 e m.2,z,dz,xz,k.sym _ _ e⟩
 exact (reach w).1

theorem triangleClique (k : Core E T c D) (ro : Robust E D)
 (dx : D x) (da : D a) (db : D b) (xa : E x a) (xb : E x b) (ab : E a b) :
 Complete E D := by
 intro i j di dj ij
 by_cases ix : i = x
 · subst i;exact universal k ro dx da db xa xb ab dj (Ne.symm ij)
 by_cases ia : i = a
 · subst i;exact universal k ro da dx db (k.sym _ _ xa) ab xb dj (Ne.symm ij)
 have xi := universal k ro dx da db xa xb ab di ix
 have ai := universal k ro da dx db (k.sym _ _ xa) ab xb di ia
 exact universal k ro di dx da (k.sym _ _ xi) (k.sym _ _ ai) xa dj (Ne.symm ij)

theorem dichotomy (k : Core E T c D) (ro : Robust E D) :
 Complete E D ∨ Thin E D := by
 by_cases b : Complete E D
 · exact .inl b
 right
 intro x i j d dx di dj dd xi xj xd ij id
 have no (u v) (du : D u) (dv : D v) (xu : E x u) (xv : E x v) (uv : E u v) :=
   b (triangleClique k ro dx du dv xu xv uv)
 have ne {z} (xz : E x z) := Ne.symm (different k xz)
 have w := ro.2 x dx
 exact matching k dx di dj dd xi xj xd ij id
   (linked k dx di xi xj ij no (w i j ⟨di,ne xi⟩ ⟨dj,ne xj⟩))
   (linked k dx di xi xd id no (w i d ⟨di,ne xi⟩ ⟨dd,ne xd⟩))

def region (S : List V) := fun i => i ∈ S

theorem paste {f : V → Fin q} (sym : ∀ i j, E i j → E j i)
 (outside : Outside E T c) (localOk : Colors E (Allowed E T c) (region T) f) :
 ∃ g, Proper E g ∧ ∀ x, x ∉ T → g x = c x := by
 refine ⟨fun i => if i ∈ T then f i else c i,?_,fun _ m => if_neg m⟩
 intro i j e
 dsimp only;split <;> split
 · exact localOk.2 i j (by assumption) (by assumption) e
 · rename_i mi mj
   exact localOk.1 i mi j ⟨mj,i,mi,sym _ _ e⟩ e
 · rename_i mi mj
   exact Ne.symm (localOk.1 j mj i ⟨mi,j,mj,e⟩ (sym _ _ e))
 exact outside i j (by assumption) (by assumption) e

theorem coreOfFailure (vs : List V) (fin : ∀ i, i ∈ vs) (sym : ∀ i j, E i j → E j i) (loop : ∀ i, ¬ E i i)
 (size : ∀ i, ∃ idx : V → Fin q, Partial.Small (E i) idx)
 (co : Conn E (region T)) (bad : ¬ ∃ f, Colors E (Allowed E T c) (region T) f) :
 Core E T c (region T) := by
 let F := region T
 obtain ⟨A,sub,crit⟩ := extract vs fin F bad
 have k : Core E T c A := ⟨sym,loop,size,fun i m r => r.1 (sub i m),crit⟩
 have ne : ∃ i, A i := by
   apply byContradiction;intro no
   exact crit.bad ⟨c,fun i m => False.elim (no ⟨i,m⟩),fun i _ m => False.elim (no ⟨i,m⟩)⟩
 obtain ⟨i,mi⟩ := ne
 have all (j) (mj : F j) : A j := by
   have w := co i j (sub i mi) mj
   clear mj
   induction w with
   | refl => exact mi
   | edge _ e m ih => exact (closed k ih e).resolve_right (fun r => r.1 m)
 have eq : A = region T := funext fun j => propext ⟨sub j,all j⟩
 exact eq ▸ k

theorem safe (vs : List V) (fin : ∀ i, i ∈ vs) (sym : ∀ i j, E i j → E j i) (loop : ∀ i, ¬ E i i)
 (size : ∀ i, ∃ idx : V → Fin q, Partial.Small (E i) idx)
 (ne : ∃ i, i ∈ T) (ro : Robust E (region T))
 (nonclique : ¬ Complete E (region T)) (branch : ¬ Thin E (region T)) :
 Cubic.Safe E q T := by
 refine ⟨ne,?_⟩
 intro p outside
 apply byContradiction;intro no
 have k := coreOfFailure (c:=p) vs fin sym loop size ro.1
   (fun ⟨_,f⟩ => no (paste sym outside f))
 exact branch ((dichotomy k ro).resolve_left nonclique)

variable {A B P : V → Prop}

theorem liftWalk (sub : ∀ i, A i → P i) (w : Walk E A x a) : Walk E P x a := by
 induction w with
 | refl m => exact .refl (sub _ m)
 | edge _ e m ih => exact .edge ih e (sub _ m)

theorem joinConn (sym : ∀ i j, E i j → E j i) (ca : Conn E A) (cb : Conn E B)
 (u : V) (ma : A u) (mb : B u) (same : ∀ i, P i ↔ A i ∨ B i) : Conn E P := by
 have go (i) (m : P i) : Walk E P u i := by
   rcases (same i).mp m with h|h
   · exact liftWalk (fun j v => (same j).mpr (.inl v)) (ca u i ma h)
   exact liftWalk (fun j v => (same j).mpr (.inr v)) (cb u i mb h)
 exact fun i j mi mj => Critical.append (reverseWalk sym (go i mi)) (go j mj)

theorem joinRobust (sym : ∀ i j, E i j → E j i) (ra : Robust E A) (rb : Robust E B)
 (ax : A x) (bx : B x) (au : A u) (bu : B u) (xu : x ≠ u)
 (same : ∀ i, P i ↔ A i ∨ B i) : Robust E P := by
 have del {F} (r : Robust E F) (v) : Cubic.Free E F v := by
   by_cases m : F v
   · exact r.2 v m
   exact fun i j s t => liftWalk (fun z p => ⟨p,fun eq => m (eq ▸ p)⟩)
     (r.1 i j s.1 t.1)
 refine ⟨joinConn sym ra.1 rb.1 x ax bx same,?_⟩
 intro v _
 have eq (i) : P i ∧ i ≠ v ↔ (A i ∧ i ≠ v) ∨ (B i ∧ i ≠ v) := by
   rw [same,or_and_right]
 by_cases h : x = v
 · subst v
   exact joinConn sym (del ra x) (del rb x) u ⟨au,Ne.symm xu⟩ ⟨bu,Ne.symm xu⟩ eq
 exact joinConn sym (del ra v) (del rb v) x ⟨ax,h⟩ ⟨bx,h⟩ eq

def Two (E : V → V → Prop) (A : V → Prop) :=
 ∀ i, A i → ∃ j l, A j ∧ A l ∧ E i j ∧ E i l ∧ j ≠ l

theorem saturated (co : Conn E P) (thin : Thin E P) (two : Two E A)
 (sub : ∀ i, A i → P i) (ax : A x) : ∀ i, P i → A i := by
 intro i m
 have w := co x i (sub x ax) m
 clear m
 induction w with
 | refl => exact ax
 | @edge y z _ e mz ih =>
   obtain ⟨j,l,aj,al,yj,yl,jl⟩ := two y ih
   by_cases jz : j = z
   · exact jz ▸ aj
   exact thin y j l z (sub _ ih) (sub _ aj) (sub _ al) mz yj yl e jl jz ▸ al

theorem merge (vs : List V) (fin : ∀ i, i ∈ vs) (sym : ∀ i j, E i j → E j i)
 (loop : ∀ i, ¬ E i i) (size : ∀ i, ∃ idx : V → Fin q, Partial.Small (E i) idx)
 (ra : Robust E A) (rb : Robust E B) (ta : Two E A) (tb : Two E B)
 (ax : A x) (bx : B x) (au : A u) (bu : B u) (xu : x ≠ u) (diff : A ≠ B)
 (same : ∀ i, region T i ↔ A i ∨ B i) :
 Complete E (region T) ∨ Cubic.Safe E q T := by
 have r := joinRobust sym ra rb ax bx au bu xu same
 by_cases h : Complete E (region T)
 · exact .inl h
 right
 apply safe vs fin sym loop size ⟨x,(same x).mpr (.inl ax)⟩ r h
 intro thin
 have sa (i) (m : A i) := (same i).mpr (.inl m)
 have sb (i) (m : B i) := (same i).mpr (.inr m)
 have pa := saturated r.1 thin ta sa ax
 have pb := saturated r.1 thin tb sb bx
 exact diff (funext fun i => propext ⟨fun m => pb i (sa i m),fun m => pa i (sb i m)⟩)

variable {R : Nat} {H : V → V → Prop}

def Short (n : Nat) (A : V → Prop) :=
 ∃ L : List V, region L = A ∧ L.length ≤ n

theorem cliqueShort (col : Proper E c) (cl : Complete E A) (ax : A x) :
 Short q A := by
 let f := fun i : Nat => if h : ∃ v, A v ∧ (c v).val = i then choose h else x
 have sub (i) : A (f i) := by
   dsimp only [f];split
   · rename_i h;exact (choose_spec h).1
   exact ax
 refine ⟨(List.range q).map f,?_,by simp⟩
 funext v;apply propext
 simp only [region,List.mem_map]
 constructor
 · rintro ⟨i,_,rfl⟩;exact sub i
 intro av
 have h : ∃ u, A u ∧ (c u).val = (c v).val := ⟨v,av,rfl⟩
 refine ⟨(c v).val,List.mem_range.mpr (c v).isLt,?_⟩
 apply byContradiction;intro ne
 apply col _ _ (cl _ _ (sub _) av ne)
 apply Fin.ext
 simp only [f,dif_pos h]
 exact (choose_spec h).2

structure Candidate (E H : V → V → Prop) (P : V → Prop) (R : Nat) (A : V → Prop) : Prop where
 sub : ∀ i, A i → P i
 robust : Robust E A
 two : Two E A
 tree : Conn H A
 short : Short (2*R+1) A

def Maximal (F : (V → Prop) → Prop) (A : V → Prop) :=
 F A ∧ ∀ B, F B → (∀ i, A i → B i) → A = B

theorem enlarge (vs : List V) (fin : ∀ i, i ∈ vs)
 (F : (V → Prop) → Prop) (S : V → Prop) (a : F S) :
 ∃ B, Maximal F B ∧ ∀ i, S i → B i := by
 by_cases m : ∀ B, F B → (∀ i, S i → B i) → S = B
 · exact ⟨S,⟨a,m⟩,fun _ t => t⟩
 simp only [not_forall,not_imp] at m
 obtain ⟨B,f,sub,ne⟩ := m
 have miss : ∃ j, B j ∧ ¬ S j := by
   apply byContradiction;intro no
   exact ne (funext fun i => propext ⟨sub i,fun t => byContradiction fun p => no ⟨i,t,p⟩⟩)
 obtain ⟨j,_bj,_nj⟩ := miss
 obtain ⟨C,c,u⟩ := enlarge vs fin F B f
 exact ⟨C,c,fun i t => u i (sub i t)⟩
termination_by (vs.filter (fun i => @decide (¬ S i) (Classical.propDecidable _))).length
decreasing_by exact shrink vs (fun i => ¬ B i) (fun i => ¬ S i) (fun i h s => h (sub i s)) j (fin j) _nj (fun h => h _bj)

structure Setup (vs : List V) (E H : V → V → Prop) (q R : Nat) : Prop where
 fin : ∀ i, i ∈ vs
 sym : ∀ i j, E i j → E j i
 loop : ∀ i, ¬ E i i
 hs : ∀ i j, H i j → H j i
 size : ∀ i, ∃ idx : V → Fin q, Partial.Small (E i) idx
 color : ∃ c : V → Fin q, Proper E c
 large : q ≤ R
 exclude : ∀ S, Cubic.Safe E q S → S.length ≤ 4*R+2 → False

variable {vs : List V}

theorem shape (s : Setup vs E H q R) (a : Candidate E H P R A) (ax : A x) :
 Complete E A ∨ Thin E A := by
 obtain ⟨L,rfl,n⟩ := a.short
 by_cases h : Complete E (region L)
 · exact .inl h
 right;apply byContradiction;intro b
 exact s.exclude L (safe vs s.fin s.sym s.loop s.size ⟨x,ax⟩ a.robust h b) (by omega)

theorem disjoint (s : Setup vs E H q R)
 (a : Maximal (Candidate E H P R) A) (b : Maximal (Candidate E H P R) B)
 (ax : A x) (bx : B x) (au : A u) (bu : B u) (xu : x ≠ u) : A = B := by
 apply byContradiction;intro diff
 let U := fun i => A i ∨ B i
 have eq (i) : U i ↔ A i ∨ B i := Iff.rfl
 have cl : Complete E U := by
   obtain ⟨L,l,n⟩ := a.1.short
   obtain ⟨M,m,k⟩ := b.1.short
   have same (i) : region (L++M) i ↔ A i ∨ B i := by
     rw [← l,← m];exact List.mem_append
   have id : region (L++M) = U := funext fun i => propext (same i)
   rw [← id]
   exact (merge vs s.fin s.sym s.loop s.size a.1.robust b.1.robust a.1.two b.1.two
     ax bx au bu xu diff same).resolve_right (fun h => s.exclude _ h (by simp;omega))
 have both : Candidate E H P R U := by
   refine ⟨fun i m => Or.elim m (a.1.sub i) (b.1.sub i),
     joinRobust s.sym a.1.robust b.1.robust ax bx au bu xu eq,?_,
     joinConn s.hs a.1.tree b.1.tree x ax bx eq,?_⟩
   · intro i h
     rcases h with t|t
     · obtain ⟨j,l,m,n,e,f,d⟩ := a.1.two i t
       exact ⟨j,l,.inl m,.inl n,e,f,d⟩
     obtain ⟨j,l,m,n,e,f,d⟩ := b.1.two i t
     exact ⟨j,l,.inr m,.inr n,e,f,d⟩
   obtain ⟨p,c⟩ := s.color
   obtain ⟨N,e,n⟩ := cliqueShort c cl (x:=x) (.inl ax)
   have := s.large
   exact ⟨N,e,by omega⟩
 exact diff ((a.2 U both (fun _ m => .inl m)).trans (b.2 U both (fun _ m => .inr m)).symm)

def Seeds (E H : V → V → Prop) (P : V → Prop) (R : Nat) :=
 ∀ i j, P i → P j → E i j → ¬ H i j → ∃ A, Candidate E H P R A ∧ A i ∧ A j

def Member (E H : V → V → Prop) (P : V → Prop) (R : Nat) (A : V → Prop) :=
 Maximal (Candidate E H P R) A ∧ ∃ i, A i

theorem splitPieces (s : Setup vs E H q R) (seeds : Seeds E H P R) :
 (∀ A, Member E H P R A → Complete E A ∨ Thin E A) ∧
 (∀ A B, Member E H P R A → Member E H P R B →
   ∀ i j, A i → B i → A j → B j → i ≠ j → A = B) ∧
 (∀ i j, P i → P j → E i j →
   (H i j ∧ ∀ A, Member E H P R A → A i → ¬ A j) ∨
   ∃ A, Member E H P R A ∧ A i ∧ A j ∧
     ∀ B, Member E H P R B → B i → B j → B = A) := by
 refine ⟨?_,?_,?_⟩
 · rintro A ⟨m,i,a⟩;exact shape s m.1 a
 · exact fun _ _ a b _ _ => disjoint s a.1 b.1
 intro i j pi pj ij
 by_cases h : ∃ A, Member E H P R A ∧ A i ∧ A j
 · obtain ⟨A,m,ai,aj⟩ := h
   exact .inr ⟨A,m,ai,aj,fun _ b bi bj => disjoint s b.1 m.1 bi ai bj aj
     (by intro eq;subst j;exact s.loop i ij)⟩
 left
 refine ⟨?_,fun A m ai aj => h ⟨A,m,ai,aj⟩⟩
 apply byContradiction;intro no
 obtain ⟨A,a,ai,aj⟩ := seeds i j pi pj ij no
 obtain ⟨B,m,sub⟩ := enlarge vs s.fin _ A a
 exact h ⟨B,⟨m,i,sub i ai⟩,sub i ai,sub j aj⟩
end Pieces
