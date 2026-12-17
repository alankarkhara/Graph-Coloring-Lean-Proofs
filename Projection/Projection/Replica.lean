import Triangle
import Enumerate
namespace Ring
open Census Width Minimal Transfer Projection Classical
variable {n k : Nat} {C P : Type} {loc : P → Fin n}
abbrev Copy (C : Type) := Bool × C
def replicated (loc : P → Fin n) (x : Copy C × P → C) :=
 (∀ i,relation edge loc (fun p => x (i,p))) ∧
 ∀ i j : Copy C,i.1≠j.1 → ∀ p,x (i,p)≠x (j,p)
theorem shift (w : Universe C) (q : 3≤w.xs.length) :
 ∃ f : C → C,(∀ i j,f i=f j → i=j) ∧ ∀ i,f i≠i := by
 have eq : card w (fun _ => True)=w.xs.length := by simp [card,number]
 obtain ⟨g,b,s⟩ := index w (fun _ => True)
 let u := fun i => choose (s ⟨i,trivial⟩)
 have h (i) : (g (u i)).val=i := congrArg Subtype.val (choose_spec (s ⟨i,trivial⟩))
 refine ⟨fun i => (g (nextV (u i))).val,?_,?_⟩
 · intro i j e
   have a := nextInj _ _ (b _ _ (Subtype.ext e))
   exact (h i).symm.trans ((congrArg (fun r => (g r).val) a).trans (h j))
 intro i e
 have a := b _ _ (Subtype.ext (e.trans (h i).symm))
 have t := nextEdge (u i)
 rw [a] at t;exact loop (by omega) _ t
theorem pull {A B : Type} (S : A → Prop) (f : A → B) (h : small k S) :
 small k (fun b => ∃ a,S a ∧ f a=b) := by
 obtain ⟨g,t⟩ := h
 let a := fun b : Subtype (fun b => ∃ a,S a ∧ f a=b) =>
   (⟨choose b.property,(choose_spec b.property).1⟩ : Subtype S)
 refine ⟨fun b => g (a b),?_⟩
 intro i j e
 exact Subtype.ext ((choose_spec i.property).2.symm.trans
   ((congrArg (fun r => f r.val) (t _ _ e)).trans (choose_spec j.property).2))
theorem replicateUpper (h : express (relation edge loc : (P → C) → Prop) (small k)) (b : 2≤k) :
 express (replicated loc : (Copy C × P → C) → Prop) (small k) := by
 apply (witness _ _).mpr
 intro x no
 by_cases bad : ∃ i,¬relation edge loc (fun p => x (i,p))
 · obtain ⟨i,e⟩ := bad
   obtain ⟨S,g,t⟩ := (witness _ _).mp h _ e
   refine ⟨_,pull S (fun p => (i,p)) g,?_⟩
   exact fun _ l a => t _ (l.1 i) (fun p m => a _ ⟨p,m,rfl⟩)
 have clash : ∃ i j : Copy C,i.1≠j.1 ∧ ∃ p,x (i,p)=x (j,p) := by
   apply byContradiction;intro g
   exact no ⟨fun i => byContradiction (fun e => bad ⟨i,e⟩),fun i j t p e => g ⟨i,j,t,p,e⟩⟩
 obtain ⟨i,j,t,p,e⟩ := clash
 let f := fun a : Bool => if a then (i,p) else (j,p)
 have s : small k (fun _ : Bool => True) := by
   refine ⟨fun a => if a.val then ⟨0,by omega⟩ else ⟨1,by omega⟩,?_⟩
   rintro ⟨a,_⟩ ⟨d,_⟩ h
   apply Subtype.ext;cases a <;> cases d <;> simp_all
 refine ⟨_,pull _ f s,?_⟩
 intro y g a
 exact g.2 i j t p ((a _ ⟨true,trivial,rfl⟩).symm.trans (e.trans (a _ ⟨false,trivial,rfl⟩)))

theorem replicateLower (w : Universe C) (q : 3≤w.xs.length)
 (h : express (replicated loc : (Copy C × P → C) → Prop) (small k)) :
 express (relation edge loc : (P → C) → Prop) (small k) := by
 obtain ⟨f,t,d⟩ := shift w q
 obtain ⟨⟨a,_⟩,_⟩ := palette w q
 let lift := fun (x : P → C) (s : Copy C × P) => if s.1.1 then f (x s.2) else x s.2
 have ok (y) (r : relation edge loc y) : replicated loc (lift y) := by
   constructor
   · rintro ⟨b,c⟩;cases b
     · exact r
     obtain ⟨g,l,e⟩ := r
     exact ⟨fun i => f (g i),fun v m p u h => l v m p u (t _ _ h),
       fun i j x y o h => e i j x y o (t _ _ h)⟩
   rintro ⟨b,c⟩ ⟨v,m⟩ e p
   cases b <;> cases v <;> simp_all [lift,Ne.symm (d (y p))]
 apply (witness _ _).mpr
 intro x bad
 obtain ⟨S,l,r⟩ := (witness _ _).mp h (lift x) (fun m => bad (m.1 (false,a)))
 refine ⟨_,pull S Prod.snd l,?_⟩
 intro y g e;apply r _ (ok y g)
 intro i a;dsimp [lift];rw [e _ ⟨i,a,rfl⟩]
theorem exactReplica (u : Universe (Fin n)) (len : u.xs.length=n) (hn : 3≤n)
 (w : Universe C) (z : Universe P) (q : 3≤w.xs.length)
 (orig : ∀ i,ports z loc i=w.xs.length-1) :
 express (replicated loc : (Copy C × P → C) → Prop) (small k) ↔ target n w.xs.length≤k := by
 rw [←exactCycle u len hn w z q orig]
 refine ⟨replicateLower w q,fun h => replicateUpper h ?_⟩
 have b := (exactCycle u len hn w z q orig).mp h
 have := Nat.mul_le_mul_right (w.xs.length-2) hn
 unfold target at b;split at b <;> omega
abbrev Vertex (n : Nat) (C P : Type) := Copy C × (Fin n ⊕ P)
def graph (loc : P → Fin n) : Vertex n C P → Vertex n C P → Prop
 | (i,.inl v),(j,.inl t) => i=j ∧ edge v t
 | (i,.inl v),(j,.inr p) => i=j ∧ v=loc p
 | (i,.inr p),(j,.inl v) => i=j ∧ v=loc p
 | (i,.inr p),(j,.inr r) => i.1≠j.1 ∧ p=r

theorem simple (hn : 3≤n) (loc : P → Fin n) :
 (∀ x : Vertex n C P,¬graph loc x x) ∧ ∀ x y : Vertex n C P,graph loc x y → graph loc y x := by
 constructor
 · rintro ⟨i,v|p⟩
   · exact fun h => loop hn _ h.2
   exact fun h => h.1 rfl
 rintro ⟨i,v|p⟩ ⟨j,t|r⟩ h
 · exact ⟨h.1.symm,sym h.2⟩
 · exact ⟨h.1.symm,h.2⟩
 · exact ⟨h.1.symm,h.2⟩
 exact ⟨Ne.symm h.1,h.2.symm⟩

def projGraph (loc : P → Fin n) (x : Copy C × P → C) :=
 ∃ f : Vertex n C P → C,(∀ i p,f (i,.inr p)=x (i,p)) ∧ ∀ u v,graph loc u v → f u≠f v

theorem projection (loc : P → Fin n) : (projGraph loc : (Copy C × P → C) → Prop)=replicated loc := by
 funext x;apply propext;constructor
 · rintro ⟨f,g,h⟩
   constructor
   · intro i
     refine ⟨fun v => f (i,.inl v),?_,?_⟩
     · rintro v _ p rfl;change x (i,p)≠f (i,.inl (loc p));rw [←g]
       exact h _ _ ⟨rfl,rfl⟩
     exact fun v w _ _ e => h _ _ ⟨rfl,e⟩
   intro i j t p;rw [←g,←g];exact h _ _ ⟨t,rfl⟩
 rintro ⟨l,b⟩
 let f := fun i => choose (l i)
 have t (i) : Colors edge (lists loc (fun p => x (i,p))) (fun _ => True) (f i) := choose_spec (l i)
 let G : Vertex n C P → C := fun u => match u.2 with | .inl v => f u.1 v | .inr p => x (u.1,p)
 refine ⟨G,fun _ _ => rfl,?_⟩
 rintro ⟨i,v|p⟩ ⟨j,w|r⟩ h
 · obtain ⟨rfl,e⟩ := h
   exact (t i).2 v w trivial trivial e
 · obtain ⟨rfl,rfl⟩ := h
   exact Ne.symm ((t i).1 _ trivial r rfl)
 · obtain ⟨rfl,rfl⟩ := h
   exact (t i).1 _ trivial p rfl
 obtain ⟨e,rfl⟩ := h
 exact b i j e p

theorem connectedGraph (hn : 3≤n) (loc : P → Fin n) (p : P) :
 Conn (graph loc : Vertex n C P → Vertex n C P → Prop) (fun _ => True) := by
 let H : Copy C → Fin n → Vertex n C P := fun i v => (i,Sum.inl v)
 let U : Copy C → P → Vertex n C P := fun i r => (i,Sum.inr r)
 let A := fun x y : Vertex n C P => Walk (graph loc) (fun _ => True) x y
 have trans {x y z} (a : A x y) (b : A y z) : A x z := by
   induction b with
   | refl => exact a
   | edge _ e h ih => exact .edge ih e h
 have rev {x y} (a : A x y) : A y x := by
   induction a with
   | refl => exact .refl trivial
   | edge _ e _ ih => exact trans (.edge (.refl trivial) ((simple hn loc).2 _ _ e) trivial) ih
 let o : Fin n := ⟨0,by omega⟩
 let rec walk (i : Copy C) (v : Fin n) : A (H i o) (H i v) := by
   by_cases e : v=o
   · subst v;exact .refl trivial
   let j : Fin n := ⟨v.val-1,by omega⟩
   have h : j.val+1=v.val := by have g : v.val≠0 := fun a => e (Fin.ext a);dsimp [j];omega
   exact .edge (walk i j) ⟨rfl,.inl h⟩ trivial
 termination_by v.val
 decreasing_by omega
 have toPort (i : Copy C) (v : Fin n ⊕ P) : A (i,v) (U i p) := by
   have k : A (H i o) (U i p) := .edge (walk i (loc p)) ⟨rfl,rfl⟩ trivial
   cases v with
   | inl v => exact trans (rev (walk i v)) k
   | inr r => exact trans (rev (.edge (walk i (loc r)) (z:=U i r) ⟨rfl,rfl⟩ trivial)) k
 rintro ⟨i,v⟩ ⟨j,w⟩ _ _
 apply trans (toPort i v);apply trans _ (rev (toPort j w))
 by_cases e : i.1=j.1
 · let m : Copy C := (!i.1,i.2)
   have h : i.1≠m.1 := by simp [m]
   exact .edge (z:=U j p) (.edge (z:=U m p) (.refl trivial) ⟨h,rfl⟩ trivial)
      ⟨Ne.symm (e ▸ h),rfl⟩ trivial
 exact .edge (.refl trivial) ⟨e,rfl⟩ trivial
open EnumTree
theorem addCount {X : Type} {A B D : X → Prop} {a b : Nat}
 (u : Amount A a) (v : Amount B b) (dis : ∀ x,A x → B x → False)
 (e : ∀ x,D x ↔ A x ∨ B x) : Amount D (a+b) := by
 obtain ⟨l,d,h,rfl⟩ := u
 obtain ⟨r,g,t,rfl⟩ := v
 refine ⟨l++r,List.pairwise_append.mpr ⟨d,g,?_⟩,fun i => by rw [List.mem_append,h,t,e],List.length_append _ _⟩
 rintro i a j b rfl;exact dis i ((h i).mp a) ((t i).mp b)
theorem neighbors (hn : 3≤n) (i : Fin n) : Amount (edge i) 2 := by
 let j : Fin n := ⟨if i.val=0 then n-1 else i.val-1,by split <;> omega⟩
 have g : j.val=if i.val=0 then n-1 else i.val-1 := rfl
 have h : (nextV i).val=if i.val+1=n then 0 else i.val+1 := rfl
 refine ⟨[j,nextV i],?_,?_,rfl⟩
 · simp;split at g <;> split at h <;> omega
 intro x;simp only [List.mem_cons,List.not_mem_nil,or_false,edge]
 split at g <;> split at h <;> omega

theorem regular (hn : 3≤n) (w : Universe C) (z : Universe P) (q : 3≤w.xs.length)
 (orig : ∀ i,ports z loc i=w.xs.length-1) (x : Vertex n C P) :
 Amount (graph loc x) (w.xs.length+1) := by
 rcases x with ⟨i,v|p⟩
 · let A := fun y : Vertex n C P => ∃ t,edge v t ∧ (i,Sum.inl t)=y
   let B := fun y : Vertex n C P => ∃ r,loc r=v ∧ (i,Sum.inr r)=y
   have a : Amount A 2 :=
     mapCount (neighbors hn v) (fun t => (i,Sum.inl t)) (fun t h => ⟨t,h,rfl⟩)
       (fun _ _ _ _ h => Sum.inl.inj (congrArg Prod.snd h)) (fun _ h => h)
   have b : Amount B (ports z loc v) :=
     mapCount (filtered z (fun r => loc r=v)) (fun r => (i,Sum.inr r)) (fun r h => ⟨r,h,rfl⟩)
       (fun _ _ _ _ h => Sum.inr.inj (congrArg Prod.snd h)) (fun _ h => h)
   rw [show w.xs.length+1=2+ports z loc v by rw [orig];omega]
   apply addCount a b
   · rintro _ ⟨_,_,rfl⟩ ⟨_,_,e⟩;cases e
   intro y;constructor
   · rcases y with ⟨j,t|r⟩
     · rintro ⟨rfl,h⟩;exact .inl ⟨_,h,rfl⟩
     rintro ⟨rfl,h⟩;exact .inr ⟨_,h.symm,rfl⟩
   rintro (⟨t,h,rfl⟩|⟨r,h,rfl⟩)
   · exact ⟨rfl,h⟩
   exact ⟨rfl,h.symm⟩
 let A := fun y : Vertex n C P => ∃ t : C,((!i.1,t),Sum.inr p)=y
 let B := fun y : Vertex n C P => y=(i,Sum.inl (loc p))
 have a : Amount A w.xs.length := by
   have e : card w (fun _ => True)=w.xs.length := by simp [card,number]
   rw [←e]
   apply mapCount (filtered w (fun _ => True)) (fun t => ((!i.1,t),Sum.inr p))
   · exact fun t _ => ⟨t,rfl⟩
   · exact fun _ _ _ _ h => congrArg (fun y => y.1.2) h
   rintro _ ⟨t,rfl⟩;exact ⟨t,trivial,rfl⟩
 apply addCount a (EnumTree.unit B _ rfl (fun _ h => h))
 · rintro _ ⟨_,rfl⟩ h;dsimp only [B] at h;have t := congrArg Prod.snd h;cases t
 intro y;constructor
 · rcases y with ⟨j,t|r⟩
   · rintro ⟨rfl,rfl⟩;exact .inr rfl
   rintro ⟨h,rfl⟩
   have k : (!i.1)=j.1 := by cases e : i.1 <;> cases g : j.1 <;> simp_all
   exact .inl ⟨j.2,by rw [k]⟩
 rintro (⟨t,rfl⟩|h)
 · exact ⟨by simp,rfl⟩
 rw [show y=(i,Sum.inl (loc p)) from h];exact ⟨rfl,rfl⟩

theorem completedCycle (u : Universe (Fin n)) (len : u.xs.length=n) (hn : 3≤n)
 (w : Universe C) (z : Universe P) (q : 3≤w.xs.length)
 (orig : ∀ i,ports z loc i=w.xs.length-1) :
 Conn (graph loc : Vertex n C P → Vertex n C P → Prop) (fun _ => True) ∧
 (∀ x : Vertex n C P,Amount (graph loc x) (w.xs.length+1)) ∧
 (express (projGraph loc : (Copy C × P → C) → Prop) (small k) ↔ target n w.xs.length≤k) := by
 let v : Fin n := ⟨0,by omega⟩
 have p : 0<ports z loc v := by rw [orig];omega
 obtain ⟨r,_⟩ := (pos z (fun i => loc i=v)).mp p
 rw [projection]
 exact ⟨connectedGraph hn loc r,regular hn w z q orig,exactReplica u len hn w z q orig⟩
end Ring
