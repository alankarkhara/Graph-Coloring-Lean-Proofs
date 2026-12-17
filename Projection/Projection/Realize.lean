import Span
namespace Census
open Classical Transfer Width Minimal
variable {V C P : Type} {E : V → V → Prop} {F D : V → Prop} {L : V → C → Prop}
theorem repair (T : Tree E) (h : Crit E D L) (v : V) (fv : D v) (a : C)
 (na : ¬L v a) :
 ∃ g : V → C, g v=a ∧ (∀ x,D x → x≠v → L x (g x)) ∧ ∀ x y,D x → D y → E x y → g x≠g y := by
 obtain ⟨g,c⟩ := h.del v fv
 obtain ⟨_,_,_,hit⟩ := force T h ⟨v,fv⟩ a
 refine ⟨fun x => if x=v then a else g x,by simp,?_,?_⟩
 · intro x fx n;simpa [n] using c.1 x ⟨fx,n⟩
 intro x y fx fy e
 by_cases i : x=v
 · subst x
   have n : y≠v := fun k => T.loop v (k ▸ e)
   simp [n]
   intro eq;exact na (eq.symm ▸ hit _ c _ fy e)
 by_cases j : y=v
 · subst y
   simp [i]
   intro eq;exact na (eq ▸ hit _ c _ fx (T.sym _ _ e))
 simpa [i,j] using c.2 x y ⟨fx,i⟩ ⟨fy,j⟩ e
theorem attach (T : Tree E) (co : Conn E D) (h : Crit E D L) (x y : V)
 (nx : ¬D x) (dy : D y) (e : E x y) (a : C) (na : ¬L y a) :
 ∃ M : V → C → Prop, Crit E (fun v => D v ∨ v=x) M := by
 let M := fun v c => if v=x then c=a else L v c ∨ (v=y ∧ c=a)
 have ne : y≠x := fun g => nx (g ▸ dy)
 have old (v) (d : D v) : v≠x := fun g => nx (g ▸ d)
 refine ⟨M,?_,?_⟩
 · rintro ⟨g,c,k⟩
   have hit : g x=a := by simpa [M] using c x (.inr rfl)
   apply h.bad
   refine ⟨g,?_,fun i j u v => k i j (.inl u) (.inl v)⟩
   intro v d
   have z := c v (.inl d)
   simp only [M,if_neg (old _ d)] at z
   rcases z with z|⟨rfl,z⟩
   · exact z
   exact False.elim (k _ _ (.inr rfl) (.inl d) e (hit.trans z.symm))
 intro v fv
 by_cases vx : v=x
 · subst v
   obtain ⟨g,z,c,k⟩ := repair T h y dy a na
   have sub (i) (p : (D i ∨ i=x) ∧ i≠x) := p.1.resolve_right p.2
   refine ⟨g,?_,fun i j u w => k i j (sub i u) (sub j w)⟩
   intro i p; simp only [M,if_neg p.2]
   by_cases iy : i=y
   · exact .inr ⟨iy,iy.symm ▸ z⟩
   exact .inl (c _ (sub _ p) iy)
 obtain ⟨g,c,k⟩ := h.del v (fv.resolve_right vx)
 let f := fun i => if i=x then a else g i
 have stay (i) (d : D i) : f i=g i := if_neg (old _ d)
 have edge (i) (d : D i) (n : i≠v) (adj : E x i) : f x≠f i := by
   rw [stay i d]
   have z := edgeOnly T co x i y nx d dy adj e
   subst i
   have l := c _ ⟨dy,n⟩
   rw [show f x=a by simp [f]]
   exact fun eq => na (eq.symm ▸ l)
 refine ⟨f,?_,?_⟩
 · rintro i ⟨d|rfl,n⟩
   · rw [stay i d];simp only [M,if_neg (old _ d)];exact .inl (c i ⟨d,n⟩)
   simp [M,f]
 rintro i j ⟨d|rfl,n⟩ ⟨b|rfl,m⟩ ij
 · rw [stay i d,stay j b]; exact k i j ⟨d,n⟩ ⟨b,m⟩ ij
 · exact Ne.symm (edge i d n (T.sym _ _ ij))
 · exact edge j b m ij
 exact False.elim (T.loop _ ij)
theorem construct (u : Universe V) (w : Universe C) (T : Tree E) (a : C)
 (co : Conn E F) (ne : ∃ v,F v) (cap : ∀ v,F v → deg u.xs E F v ≤ w.xs.length) :
 ∃ L : V → C → Prop, Crit E F L := by
 apply build u T co ne (fun D => ∃ M : V → C → Prop, Crit E D M)
 · intro x _
   refine ⟨fun _ _ => False,?_,?_⟩
   · rintro ⟨g,c,_⟩;exact c x rfl
   rintro v rfl
   exact ⟨fun _ => a,fun _ h => h.2 h.1,fun _ _ h => False.elim (h.2 h.1)⟩
 rintro D sub c ⟨M,h⟩ x y fx nx dy e
 have lt : deg u.xs E D y < deg u.xs E F y :=
   strict (u.all x) (fun v z => ⟨z.1,sub v z.2⟩) (fun z => nx z.2) ⟨T.sym _ _ e,fx⟩
 have := cap _ (sub _ dy)
 have := localDegree u w T a h y dy
 have := compl w (M y)
 obtain ⟨t,p⟩ := (pos w (fun t => ¬M y t)).mp (by omega)
 exact attach T c h x y nx dy e t p
theorem display (w : Universe C) (z : Universe P) (a : C) (R : C → Prop) (S : P → Prop)
 (h : card w R ≤ card z S) (nz : 0<card z S → 0<card w R) :
 ∃ f : P → C, ∀ c, R c ↔ ∃ p, S p ∧ f p=c := by
 obtain ⟨g,i⟩ := embed w z h
 by_cases e : ∃ p,S p
 · obtain ⟨c,hc⟩ := (pos w R).mp (nz ((pos z S).mpr e))
   let Q := fun p => ∃ x,(g x).val = p
   let f := fun p => if b : Q p then (choose b).val else c
   refine ⟨f,?_⟩
   intro d
   constructor
   · intro hd
     let x : Subtype R := ⟨d,hd⟩
     have t : Q (g x).val := ⟨x,rfl⟩
     refine ⟨_,(g x).property,?_⟩
     rw [show f (g x).val=(choose t).val by simp [f,t]]
     exact congrArg Subtype.val (i _ x (Subtype.ext (choose_spec t)))
   rintro ⟨p,_,rfl⟩
   dsimp [f];split
   · rename_i hx;exact (choose hx).property
   exact hc
 refine ⟨fun _ => a,?_⟩
 intro c;constructor
 · intro k;have := (pos w R).mpr ⟨c,k⟩
   exact False.elim (e ((pos z S).mp (by omega)))
 rintro ⟨p,m,_⟩;exact False.elim (e ⟨p,m⟩)
theorem transport {M : V → C → Prop} (h : Crit E F L) (e : ∀ v,F v → ∀ a,L v a ↔ M v a) :
 Crit E F M := by
 constructor
 · rintro ⟨g,c,d⟩
   exact h.bad ⟨g,fun v t => (e v t _).mpr (c v t),d⟩
 intro v t
 obtain ⟨g,c,d⟩ := h.del v t
 exact ⟨g,fun i k => (e i k.1 _).mp (c i k),d⟩
noncomputable def ports (z : Universe P) (atV : P → V) (v : V) := card z (fun p => atV p=v)
def Eligible (u : Universe V) (E : V → V → Prop) (q : Nat) (p : V → Nat) (F : V → Prop) :=
 Conn E F ∧ (∃ v,F v) ∧ (∀ v,F v → deg u.xs E F v ≤ limit q (p v)) ∧
 (∀ v,F v → q ≤ deg u.xs E F v + p v)
theorem visible (u : Universe V) (w : Universe C) (z : Universe P) (T : Tree E)
 (a : C) (atV : P → V) :
 (∃ x : P → C, Crit E F (lists atV x)) ↔ Eligible u E w.xs.length (ports z atV) F := by
 constructor
 · rintro ⟨x,h⟩
   let L := lists atV x
   have info (v) (fv : F v) :
       deg u.xs E F v≤limit w.xs.length (ports z atV v) ∧
       w.xs.length≤deg u.xs E F v+ports z atV v := by
     have eq := localDegree u w T a h v fv
     have m := compl w (L v)
     change deg u.xs E F v=card w (L v) at eq
     have get (t : Subtype (fun c => ¬L v c)) : ∃ p,atV p=v ∧ x p=t.val := by
       apply byContradiction;intro no
       exact t.property (fun p e f => no ⟨p,e,f⟩)
     have le : card w (fun c => ¬L v c)≤ports z atV v := by
       apply compare w z (fun t => ⟨choose (get t),(choose_spec (get t)).1⟩)
       intro i j e
       exact Subtype.ext ((choose_spec (get i)).2.symm.trans
         ((congrArg x (congrArg Subtype.val e)).trans (choose_spec (get j)).2))
     unfold limit
     split
     · omega
     rename_i p
     obtain ⟨k,r⟩ := (pos z (fun i => atV i=v)).mp (Nat.pos_of_ne_zero p)
     have := (pos w (fun c => ¬L v c)).mpr ⟨x k,fun l => l k r rfl⟩
     omega
   exact ⟨conn T h,inhabitedCore a h,fun v f => (info v f).1,fun v f => (info v f).2⟩
 rintro ⟨co,ne,cap,lo⟩
 obtain ⟨L,h⟩ := construct u w T a co ne (fun v f => by have := cap v f; unfold limit at this;split at this <;> omega)
 have localWord (v) (f : F v) : ∃ g : P → C, ∀ c, ¬L v c ↔ ∃ p,atV p=v ∧ g p=c := by
   have := localDegree u w T a h v f
   have := compl w (L v)
   have := lo v f
   have m := cap v f
   unfold limit at m
   unfold ports at *
   apply display w z a
   · omega
   have nn : 0<w.xs.length := List.length_pos_of_mem (w.all a)
   intro n;split at m <;> omega
 let x := fun p => if t : F (atV p) then choose (localWord _ t) p else a
 refine ⟨x,transport h ?_⟩
 intro v fv c
 constructor
 · intro k p e d
   subst v
   rw [show x p=choose (localWord _ fv) p by simp [x,fv]] at d
   exact ((choose_spec (localWord _ fv) c).mpr ⟨p,rfl,d⟩) k
 intro l
 apply byContradiction;intro no
 obtain ⟨p,e,d⟩ := (choose_spec (localWord _ fv) c).mp no
 subst v
 exact l p rfl (by simpa [x,fv] using d)
open Projection
theorem generalWidth (u : Universe V) (w : Universe C) (z : Universe P) (T : Tree E)
 (a : C) (rich : Rich C) (q : 2≤w.xs.length) (atV : P → V) (r : Nat) :
 express (relation E atV : (P → C) → Prop) (small r) ↔
 ∀ F, Eligible u E w.xs.length (ports z atV) F → (w.xs.length-2)*card u F+2≤r := by
 rw [exactWidth atV T u.xs u.all a rich r]
 constructor
 · intro h F e
   obtain ⟨x,k⟩ := (visible u w z T a atV).mpr e
   rw [←criticalCount u w T a q k];exact (bound _ _ _).mp (h x F k)
 intro h x F k
 apply (bound (grid u w) _ _).mpr
 rw [criticalCount u w T a q k]
 exact h F ((visible u w z T a atV).mp ⟨x,k⟩)
def Bounded (u : Universe V) (E : V → V → Prop) (q : Nat) (F : V → Prop) :=
 Conn E F ∧ (∃ v,F v) ∧ ∀ v,F v → deg u.xs E F v ≤ q-1
def Original (u : Universe V) (E : V → V → Prop) (q : Nat) (p : V → Nat) :=
 ∀ v, 0<p v ∧ p v+deg u.xs E (fun _ => True) v=q+1
theorem treeWidth (u : Universe V) (w : Universe C) (z : Universe P) (T : Tree E)
 (a : C) (rich : Rich C) (q : 3≤w.xs.length) (atV : P → V)
 (orig : Original u E w.xs.length (ports z atV)) (r : Nat) :
 express (relation E atV : (P → C) → Prop) (small r) ↔
 ∀ B, Bounded u E w.xs.length B → (w.xs.length-2)*card u B+2≤r := by
 rw [generalWidth u w z T a rich (by omega)]
 constructor
 · intro h B b
   obtain ⟨A,s,l,g⟩ := enlarge (F:=fun _ => True) (p:=ports z atV) T u.nd u.all
     (by omega) b.1 (fun _ _ => trivial) b.2.2 (fun v _ => by have := orig v;omega)
   obtain ⟨v,t⟩ := b.2.1
   exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ l) 2)
     (h A ⟨s.conn,⟨v,s.start v t⟩,s.cap,g⟩)
 intro h B b
 refine h B ⟨b.1,b.2.1,?_⟩
 intro v f
 have e := b.2.2.1 v f
 simpa [limit,Nat.ne_of_gt (orig v).1] using e
end Census
