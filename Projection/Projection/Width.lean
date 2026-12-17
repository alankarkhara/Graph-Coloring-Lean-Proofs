import Minimal
import Kernels
namespace Width
open Minimal Classical Projection
variable {V P C : Type}
variable {E : V → V → Prop} {F : V → Prop} {L : V → C → Prop}
structure Tree (E : V → V → Prop) : Prop where
 sym : ∀ x y, E x y → E y x
 loop : ∀ x, ¬ E x x
 forest : Forest E
 cross : ∀ S : V → Prop, (∃ x, S x) → (∃ x, ¬ S x) → ∃ x y, S x ∧ ¬ S y ∧ E x y
structure Crit (E : V → V → Prop) (F : V → Prop) (L : V → C → Prop) : Prop where
 bad : ¬ ∃ g, Colors E L F g
 del : ∀ x, F x → ∃ g, Colors E L (fun v => F v ∧ v ≠ x) g
inductive Walk (E : V → V → Prop) (F : V → Prop) (x : V) : V → Prop where
 | refl : F x → Walk E F x x
 | edge {y z} : Walk E F x y → E y z → F z → Walk E F x z
def Conn (E : V → V → Prop) (F : V → Prop) := ∀ x y, F x → F y → Walk E F x y
theorem conn (T : Tree E) (h : Crit E F L) : Conn E F := by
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
 have q : ¬ R v := fun t => p (.edge t (T.sym _ _ e) fu)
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
def subE (E : V → V → Prop) (F : V → Prop) (x y : Subtype F) := E x.val y.val
def subL (L : V → C → Prop) (F : V → Prop) (x : Subtype F) := L x.val
theorem inheritTree (T : Tree E) : Forest (subE E F) := by
 intro r a b e k w
 apply Subtype.ext;apply T.forest _ _ _ e k
 clear k
 induction w with
 | start ne => exact .start (fun t => ne (Subtype.ext t))
 | step _ m ne ih => exact .step ih m (fun t => ne (Subtype.ext t))
theorem force (T : Tree E) (h : Crit E F L) (r : Subtype F)
 (base : C) :
 ∃ f : Subtype (subE E F r) → Subtype (L r.val),
 (∀ i j, f i=f j → i=j) ∧ (∀ a, ∃ i,f i=a) ∧
 ∀ g, Colors E L (fun v => F v ∧ v ≠ r.val) g →
    ∀ y, F y → E r.val y → L r.val (g y) := by
 have bad : ¬ ∃ g, Colors (subE E F) (subL L F) (fun _ => True) g := by
   rintro ⟨g,a,b⟩; apply h.bad
   refine ⟨fun v => if p : F v then g ⟨v,p⟩ else base,?_,?_⟩
   · intro v p;dsimp only;rw [dif_pos p];exact a ⟨v,p⟩ trivial
   intro u v p q e;dsimp only;rw [dif_pos p,dif_pos q];exact b _ _ trivial trivial e
 have del (x : Subtype F) : ∃ g, Colors (subE E F) (subL L F) (fun v => v ≠ x) g := by
   obtain ⟨g,a,b⟩ := h.del x.val x.property
   exact ⟨fun v => g v.val,fun v t => a _ ⟨v.property,fun e => t (Subtype.ext e)⟩,
     fun u v p q => b _ _ ⟨u.property,fun e => p (Subtype.ext e)⟩ ⟨v.property,fun e => q (Subtype.ext e)⟩⟩
 obtain ⟨f,a,b,t⟩ := forcedDegree (fun _ _ => T.sym _ _) (fun _ => T.loop _) (inheritTree T)
   _ bad del r
 refine ⟨f,a,b,?_⟩
 rintro g ⟨u,v⟩ y fy e
 let i : Subtype (subE E F r) := ⟨⟨y,fy⟩,e⟩
 have z : g y = (f i).val := t i (fun w => g w.val)
   ⟨fun w ne => u _ ⟨w.property,fun k => ne (Subtype.ext k)⟩,
   fun w w' n m => v _ _ ⟨w.property,fun k => n (Subtype.ext k)⟩
     ⟨w'.property,fun k => m (Subtype.ext k)⟩⟩
 rw [z];exact (f i).property
theorem edgeOnly (T : Tree E) (co : Conn E F) (x y z : V)
 (nx : ¬F x) (fy : F y) (fz : F z) (ey : E x y) (ez : E x z) : y = z := by
 apply T.forest _ _ _ ey ez
 have a := co _ _ fy fz
 clear ez fz
 induction a with
 | refl => exact .start (fun e => nx (e ▸ fy))
 | edge _ e f ih => exact .step ih e (fun k => nx (k ▸ f))
theorem growConn (T : Tree E) (co : Conn E F) (x y : V) (fy : F y) (e : E x y) :
 Conn E (fun v => F v ∨ v=x) := by
 let U := fun v => F v ∨ v=x
 have append {a b c} (h : Walk E U a b) (k : Walk E F b c) : Walk E U a c := by
   induction k with
   | refl => exact h
   | edge _ m f ih => exact .edge ih m (.inl f)
 intro u v hu hv
 rcases hu with f|rfl <;> rcases hv with g|rfl
 · exact append (.refl (.inl f)) (co u v f g)
 · exact .edge (append (.refl (.inl f)) (co u y f fy)) (T.sym _ _ e) (.inr rfl)
 · exact append (.edge (.refl (.inr rfl)) e (.inl fy)) (co y v fy g)
 exact .refl (.inr rfl)
noncomputable def weight (vs : List V) (Q : V → Prop) := (vs.filter (fun v => decide (Q v))).length
theorem extend (T : Tree E) (vs : List V) (fin : ∀ v, v ∈ vs)
 (F : V → Prop) (co : Conn E F) (ne : ∃ x,F x)
 (two : ∀ x, ¬F x → ∀ a, ∃ b, L x b ∧ b ≠ a)
 (g : V → C) (cg : Colors E L F g) :
 ∃ k, Colors E L (fun _ => True) k := by
 by_cases more : ∃ v, ¬ F v
 · obtain ⟨y,x,fy,nx,yx⟩ := T.cross F ne more
   obtain ⟨b,l,d⟩ := two x nx (g y)
   let U := fun v => F v ∨ v=x
   let k := fun v => if v = x then b else g v
   have old (v) (p : F v) : k v=g v := by have h : v ≠ x := fun e => nx (e ▸ p); simp [k,h]
   have hit (v) (f : F v) (e : E x v) : k x ≠ k v := by
     rw [old v f,edgeOnly T co x v y nx f fy e (T.sym _ _ yx)]
     simpa [k] using d
   have ck : Colors E L U k := by
     constructor
     · rintro v (f|rfl)
       · rw [old v f];exact cg.1 v f
       simpa [k] using l
     rintro u v (p|rfl) (q|rfl) e
     · rw [old u p,old v q];exact cg.2 u v p q e
     · exact Ne.symm (hit u p (T.sym _ _ e))
     · exact hit v q e
     exact False.elim (T.loop _ e)
   exact extend T vs fin U (growConn T co x y fy (T.sym _ _ yx))
     ⟨x,.inr rfl⟩ (fun v n => two v (fun f => n (.inl f))) k ck
 have all (v) : F v := Classical.byContradiction fun n => more ⟨v,n⟩
 exact ⟨g,fun v _ => cg.1 v (all _),fun u v _ _ => cg.2 u v (all _) (all _)⟩
termination_by weight vs (fun x => ¬ F x)
decreasing_by
 exact shrink vs (fun v => ¬ U v) (fun v => ¬ F v) (fun v n f => n (.inl f)) x (fin x) nx (fun n => n (.inr rfl))
def lists (atV : P → V) (x : P → C) (v : V) (a : C) :=
 ∀ p, atV p = v → x p ≠ a
def relation (E : V → V → Prop) (atV : P → V) (x : P → C) :=
 ∃ g, Colors E (lists atV x) (fun _ => True) g
def small {A : Type} (w : Nat) (F : A → Prop) :=
 ∃ f : Subtype F → Fin w, ∀ a b, f a = f b → a=b
def tokens (F : V → Prop) (L : V → C → Prop) (u : V × C) :=
 F u.1 ∧ ¬L u.1 u.2
def Rich (C : Type) := ∀ a b : C, ∃ c, c ≠ a ∧ c ≠ b
variable (atV : P → V)
theorem upper (vs : List V) (fin : ∀ v,v ∈ vs) (w : Nat)
 (cap : ∀ (x : P → C) F, Crit E F (lists atV x) → small w (tokens F (lists atV x))) :
 express (relation E atV : (P → C) → Prop) (small w) := by
 apply (witness _ _).mpr
 intro x bad
 obtain ⟨D,_,h⟩ := extract vs fin (fun _ => True) (E:=E) (L:=lists atV x) bad
 obtain ⟨f,inj⟩ := cap x D h
 let A := Subtype (tokens D (lists atV x))
 have port (d : A) : ∃ p, atV p = d.val.1 ∧ x p = d.val.2 := by
   apply Classical.byContradiction;intro no
   exact d.property.2 (fun p e t => no ⟨p,e,t⟩)
 let pick := fun d => Classical.choose (port d)
 have info (d) : atV (pick d) = d.val.1 ∧ x (pick d) = d.val.2 := Classical.choose_spec (port d)
 let S := fun p => ∃ d, pick d = p
 refine ⟨S,?_,?_⟩
 · refine ⟨fun p => f (Classical.choose p.property),?_⟩
   intro a b e
   have k := inj _ _ e
   apply Subtype.ext
   exact (Classical.choose_spec a.property).symm.trans
      ((congrArg pick k).trans (Classical.choose_spec b.property))
 rintro y ⟨g,c,e⟩ agree
 apply h.bad
 refine ⟨g,?_,fun u v _ _ => e _ _ trivial trivial⟩
 intro v dv p pv xp
 let d : A := ⟨(v,g v),dv,fun t => t p pv xp⟩
 exact c v trivial (pick d) (info d).1
   ((agree (pick d) ⟨d,rfl⟩).symm.trans (info d).2)
theorem lower (T : Tree E) (vs : List V) (fin : ∀ v,v ∈ vs)
 (base : C) (rich : Rich C) (w : Nat)
 (desc : express (relation E atV : (P → C) → Prop) (small w))
 (x : P → C) (D : V → Prop) (h : Crit E D (lists atV x)) :
 small w (tokens D (lists atV x)) := by
 let z := fun p => if D (atV p) then x p else base
 have bad : ¬ relation E atV z := by
   rintro ⟨g,a,b⟩;apply h.bad
   refine ⟨g,?_,fun u v _ _ => b _ _ trivial trivial⟩
   intro u d p e;simpa [z,e,d] using a u trivial p e
 obtain ⟨S,⟨f,inj⟩,reject⟩ := (witness _ _).mp desc z bad
 let A := Subtype (tokens D (lists atV x))
 have hit (t : A) : ∃ p, S p ∧ atV p = t.val.1 ∧ x p = t.val.2 := by
   let r := t.val.1
   let a := t.val.2
   have dr : D r := t.property.1
   have no : ¬lists atV x r a := t.property.2
   apply Classical.byContradiction;intro missing
   obtain ⟨g,ok⟩ := h.del r dr
   obtain ⟨_,_,_,forced⟩ := force T h ⟨r,dr⟩ base
   let k := fun v => if v=r then a else g v
   let M := fun v b => ∀ p, S p → atV p = v → z p ≠ b
   have side (v) (d : D v) (e : E r v) : k r ≠ k v := by
     have ne : v ≠ r := by intro eq; subst v;exact T.loop _ e
     have l : lists atV x r (g v) := forced g ok v d e
     simp only [k,if_pos rfl,if_neg ne]
     exact fun eq => no (eq.symm ▸ l)
   have good : Colors E M D k := by
     constructor
     · intro v d p sp pv
       by_cases e : v=r
       · rw [e] at pv ⊢
         have n : x p ≠ a := fun eq => missing ⟨p,sp,pv,eq⟩
         simpa [k,z,pv,dr] using n
       simpa [z,k,e,pv,d] using ok.1 v ⟨d,e⟩ p pv
     intro u v du dv e
     by_cases b : u=r
     · subst u;exact side _ dv e
     by_cases c : v=r
     · subst v;exact Ne.symm (side _ du (T.sym _ _ e))
     simpa [k,b,c] using ok.2 _ _ ⟨du,b⟩ ⟨dv,c⟩ e
   have outside (v) (n : ¬D v) (a : C) : ∃ b, M v b ∧ b ≠ a := by
     obtain ⟨b,k1,k2⟩ := rich base a
     exact ⟨b,fun p _ e => by simpa [z,e,n] using Ne.symm k1,k2⟩
   obtain ⟨j,c,pr⟩ := extend T vs fin D (conn T h) ⟨r,dr⟩ outside k good
   let y := fun p => if S p then z p else Classical.choose (rich (j (atV p)) base)
   apply reject y _ (fun p s => by simp [y,s])
   refine ⟨j,?_,pr⟩
   intro v _ p pv
   subst v
   by_cases s : S p
   · simpa [y,s] using c _ trivial p s rfl
   simpa [y,s] using (Classical.choose_spec (rich (j (atV p)) base)).1
 let pick := fun t => Classical.choose (hit t)
 have spec (t) : S (pick t) ∧ atV (pick t)=t.val.1 ∧ x (pick t)=t.val.2 := Classical.choose_spec (hit t)
 refine ⟨fun t => f ⟨pick t,(spec t).1⟩,?_⟩
 intro u v e
 have eq : pick u = pick v := congrArg Subtype.val (inj _ _ e)
 exact Subtype.ext (Prod.ext ((spec u).2.1.symm.trans ((congrArg atV eq).trans (spec v).2.1))
   ((spec u).2.2.symm.trans ((congrArg x eq).trans (spec v).2.2)))
theorem exactWidth (T : Tree E) (vs : List V) (fin : ∀ v,v ∈ vs)
 (base : C) (rich : Rich C) (w : Nat) :
 express (relation E atV : (P → C) → Prop) (small w) ↔
 ∀ (x : P → C) D, Crit E D (lists atV x) → small w (tokens D (lists atV x)) :=
 ⟨lower atV T vs fin base rich w,upper atV vs fin w⟩
#print axioms exactWidth
end Width
