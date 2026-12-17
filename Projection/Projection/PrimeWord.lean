import Diameter
namespace Census
open Classical Width Minimal Transfer Projection
variable {V C P : Type} {E : V → V → Prop} {F : V → Prop}
def avail (loc : P → V) (x : P → C) (S : P → Prop) (v : V) (c : C) :=
 ∀ i,S i → loc i=v → x i≠c
def extendible (E : V → V → Prop) (loc : P → V) (x : P → C) (S : P → Prop) :=
 ∃ g, Colors E (avail loc x S) (fun _ => True) g
def Prime (E : V → V → Prop) (loc : P → V) (x : P → C) (S : P → Prop) :=
 ¬extendible E loc x S ∧ ∀ i,S i → extendible E loc x (fun j => S j ∧ j≠i)
variable {loc : P → V} {x : P → C} {S : P → Prop}
theorem completion (rich : Rich C) :
 extendible E loc x S ↔ ∃ y, relation E loc y ∧ agree S x y := by
 constructor
 · rintro ⟨g,h,e⟩
   let f := fun i => choose (rich (g (loc i)) (g (loc i)))
   refine ⟨fun i => if S i then x i else f i,⟨g,?_,e⟩,fun i t => by simp [t]⟩
   rintro v _ i rfl
   dsimp only;split
   · exact h _ trivial _ (by assumption) rfl
   exact (choose_spec (rich _ _)).1
 rintro ⟨y,⟨g,h,e⟩,d⟩
 refine ⟨g,?_,e⟩
 intro v _ i t k;rw [d i t];exact h v trivial i k
theorem primeSub {S : P → Prop} (z : Universe P) (h : ¬extendible E loc x S) :
 ∃ D, (∀ i,D i → S i) ∧ Prime E loc x D := by
 by_cases a : ∀ i,S i → extendible E loc x (fun j => S j ∧ j≠i)
 · exact ⟨S,fun _ t => t,h,a⟩
 have e : ∃ i,S i ∧ ¬extendible E loc x (fun j => S j ∧ j≠i) := by
   apply byContradiction; intro no
   exact a (fun i t => byContradiction fun g => no ⟨i,t,g⟩)
 obtain ⟨i,_t,g⟩ := e
 obtain ⟨D,d,b⟩ := primeSub z g
 exact ⟨D,fun j u => (d j u).1,b⟩
termination_by card z S
decreasing_by exact shrink z.xs _ S (fun _ t => t.1) i (z.all i) _t (fun k => k.2 rfl)
theorem missing {v : V} {c : C} (h : ¬avail loc x S v c) :
 ∃ i,S i ∧ loc i=v ∧ x i=c := by
 apply byContradiction;intro no
 exact h (fun i t k e => no ⟨i,t,k,e⟩)
theorem demand (u : Universe V) (w : Universe C) (z : Universe P) (T : Tree E)
 (a : C) (h : Crit E F (avail loc x S)) (v : V) (fv : F v) :
 w.xs.length ≤ deg u.xs E F v + ports z loc v := by
 let L := avail loc x S
 have l := localDegree u w T a h v fv
 have m := compl w (L v)
 change deg u.xs E F v=card w (L v) at l
 let R := fun c => ¬L v c
 have g (c : Subtype R) := missing (loc:=loc) (x:=x) (S:=S) (v:=v) (c:=c.val) c.property
 have t : card w R ≤ ports z loc v := by
   apply compare w z (fun c => ⟨choose (g c),(choose_spec (g c)).2.1⟩)
   intro i j e
   exact Subtype.ext ((choose_spec (g i)).2.2.symm.trans
     ((congrArg x (congrArg Subtype.val e)).trans (choose_spec (g j)).2.2))
 dsimp only [R] at t;omega
theorem essential (h : Prime E loc x S) (k : Crit E F (avail loc x S)) (i : P) (si : S i) :
 F (loc i) ∧ ∀ j,S j → loc j=loc i → x j=x i → j=i := by
 obtain ⟨g,l,e⟩ := h.2 i si
 have hit : F (loc i) ∧ x i=g (loc i) := by
   apply byContradiction;intro no
   apply k.bad
   refine ⟨g,?_,fun v w _ _ => e v w trivial trivial⟩
   rintro v fv j sj rfl eq
   by_cases a : j=i
   · subst j;exact no ⟨fv,eq⟩
   exact l _ trivial j ⟨sj,a⟩ rfl eq
 refine ⟨hit.1,?_⟩
 intro j s r f
 exact byContradiction fun t => l _ trivial j ⟨s,t⟩ r (f.trans hit.2)
theorem exponent (u : Universe V) (w : Universe C) (z : Universe P) (T : Tree E)
 (a : C) (q : 2≤w.xs.length) (h : Prime E loc x S) (k : Crit E F (avail loc x S)) :
 card z S=(w.xs.length-2)*card u F+2 := by
 rw [←criticalCount u w T a q k]
 apply Nat.le_antisymm
 · apply compare z (grid u w) (fun i => ⟨(loc i.val,x i.val),(essential h k _ i.property).1,
      fun g => g _ i.property rfl rfl⟩)
   intro i j e
   have f : (loc i.val,x i.val)=(loc j.val,x j.val) := congrArg Subtype.val e
   exact Subtype.ext ((essential h k _ j.property).2 _ i.property (congrArg Prod.fst f) (congrArg Prod.snd f))
 have g (d : Subtype (tokens F (avail loc x S))) :=
   missing (loc:=loc) (x:=x) (S:=S) (v:=d.val.1) (c:=d.val.2) d.property.2
 apply compare (grid u w) z (fun d => ⟨choose (g d),(choose_spec (g d)).1⟩)
 intro i j e
 have f : choose (g i)=choose (g j) := congrArg Subtype.val e
 obtain ⟨_,b,c⟩ := choose_spec (g i)
 obtain ⟨_,d,r⟩ := choose_spec (g j)
 rw [f] at b c
 exact Subtype.ext (Prod.ext (b.symm.trans d) (c.symm.trans r))
theorem fullSize (u : Universe V) (w : Universe C) (z : Universe P) (T : Tree E)
 (a : C) (q : 3≤w.xs.length) (loc : P → V) (v : V)
 (orig : Original u E w.xs.length (ports z loc)) :
 ∃ (x : P → C) (S : P → Prop), Prime E loc x S ∧ card z S=(w.xs.length-2)*u.xs.length+2 := by
 let d := deg u.xs E (fun _ => True)
 have le (i) : d i≤w.xs.length := by
   have g := orig i;dsimp [d];omega
 obtain ⟨L,h⟩ := construct u w T a (connected T) ⟨v,trivial⟩ (fun i _ => le i)
 let R := fun j => d (loc j)<w.xs.length
 have dec (i) : ∃ f : P → C, ∀ c, ¬L i c ↔ ∃ j, (R j ∧ loc j=i) ∧ f j=c := by
   have eq : d i=card w (L i) := localDegree u w T a h i trivial
   have c := compl w (L i)
   apply display w z a
   · by_cases l : d i<w.xs.length
     · have b : ports z loc i ≤ card z (fun j => R j ∧ loc j=i) :=
         mono (fun j e => ⟨by dsimp only [R];rw [e];exact l,e⟩)
       have g : ports z loc i+d i=w.xs.length+1 := (orig i).2
       omega
     omega
   intro n
   obtain ⟨j,r,e⟩ := (pos z _).mp n
   dsimp only [R] at r;rw [e] at r;omega
 let f := fun j => choose (dec (loc j)) j
 have k : Crit E (fun _ => True) (avail loc f R) := by
   apply transport h
   intro i _ c
   constructor
   · rintro l j r e b
     subst i
     exact ((choose_spec (dec _) c).mpr ⟨j,⟨r,rfl⟩,b⟩) l
   intro l;apply byContradiction;intro no
   obtain ⟨j,⟨r,e⟩,b⟩ := (choose_spec (dec i) c).mp no
   subst i;exact l j r rfl b
 obtain ⟨S,sub,b⟩ := primeSub (E:=E) (loc:=loc) (x:=f) (S:=R) z k.bad
 have t : Crit E (fun _ => True) (avail loc f S) := by
   refine ⟨b.1,?_⟩
   intro i p
   obtain ⟨g,c,e⟩ := k.del i p
   exact ⟨g,fun j v k r => c j v k (sub k r),e⟩
 have l := exponent u w z T a (by omega) b t
 have eq : card u (fun _ => True)=u.xs.length := by simp [card,number]
 exact ⟨f,S,b,by rw [eq] at l;exact l⟩
def Feasible (u : Universe V) (E : V → V → Prop) (q K : Nat) (F : V → Prop) :=
 Conn E F ∧ (∃ v,F v) ∧ (∀ v,F v → deg u.xs E F v ≤ q) ∧
 ∀ B,Bounded u E q B → (∀ v,B v → F v) → card u B≤K
theorem reduce (u : Universe V) (w : Universe C) (z : Universe P) (T : Tree E)
 (a : C) (rich : Rich C) (q : 3≤w.xs.length) (K : Nat)
 (d : express (relation E loc : (P → C) → Prop) (small ((w.xs.length-2)*K+2)))
 (h : Prime E loc x S) :
 ∃ F,Feasible u E w.xs.length K F ∧ card z S=(w.xs.length-2)*card u F+2 := by
 obtain ⟨F,_,k⟩ := extract (E:=E) (L:=avail loc x S) u.xs u.all (fun _ => True) h.1
 refine ⟨F,⟨conn T k,inhabitedCore a k,?_,?_⟩,exponent u w z T a (by omega) h k⟩
 · intro i f;rw [localDegree u w T a k i f];exact List.length_filter_le _ _
 intro B b sub
 apply transferCap T u.nd u.all (by omega) (demand u w z T a k) K _ b.1 b.2.1 sub b.2.2
 intro A c n m l
 have p := (generalWidth u w z T a rich (by omega) loc _).mp d A ⟨c,n,m,l⟩
 have e : (w.xs.length-2)*card u A≤(w.xs.length-2)*K := by omega
 exact Nat.le_of_mul_le_mul_left e (by omega)
end Census
