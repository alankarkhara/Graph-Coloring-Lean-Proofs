import ListCount
namespace EnumTree
open Classical Census Width Minimal Transfer
variable {V C P : Type} {loc : P → V} {R : V × C → Prop} {W : P → C → Prop}
structure Display (loc : P → V) (R : V × C → Prop) (W : P → C → Prop) : Prop where
 hit : ∀ i c,W i c → R (loc i,c)
 cover : ∀ v c,R (v,c) → ∃ i,loc i=v ∧ W i c
 fn : ∀ i a b,W i a → W i b → a=b
 uniq : ∀ i j c,loc i=loc j → W i c → W j c → i=j

def free (loc : P → V) (W : P → C → Prop) (v : V) (i : P) := loc i=v ∧ ∀ c,¬W i c
theorem freeCount (w : Universe C) (z : Universe P) (d : Display loc R W) (v : V) :
 card z (free loc W v)=ports z loc v-card w (fun c => R (v,c)) := by
 let A := fun i => loc i=v ∧ ∃ c,W i c
 have e : card z A=card w (fun c => R (v,c)) := by
   apply Nat.le_antisymm
   · let f := fun i : Subtype A => choose i.property.2
     have h (i : Subtype A) : W i.val (f i) := choose_spec i.property.2
     apply compare z w (fun i => ⟨f i,by rw [←i.property.1];exact d.hit _ _ (h i)⟩)
     intro i j e
     have k : f i=f j := congrArg Subtype.val e
     exact Subtype.ext (d.uniq _ _ _ (i.property.1.trans j.property.1.symm) (h i) (k.symm ▸ h j))
   let p := fun c : Subtype (fun c => R (v,c)) => d.cover v c.val c.property
   apply compare w z (fun c => ⟨choose (p c),(choose_spec (p c)).1,c.val,(choose_spec (p c)).2⟩)
   intro a b e
   have k : choose (p a)=choose (p b) := congrArg Subtype.val e
   exact Subtype.ext (d.fn _ _ _ (choose_spec (p a)).2 (k.symm ▸ (choose_spec (p b)).2))
 have t : ports z loc v=card z A+card z (free loc W v) := by
   unfold ports card
   generalize z.xs=l
   induction l with
   | nil => rfl
   | cons i l ih =>
     rw [step,step,step,ih]
     by_cases k : loc i=v
     · rw [if_pos k]
       by_cases a : ∃ c,W i c
       · obtain ⟨c,h⟩ := a
         rw [if_pos (show A i from ⟨k,c,h⟩),if_neg (show ¬free loc W v i from fun t => t.2 c h)];omega
       rw [if_neg (show ¬A i from fun t => a t.2),if_pos (show free loc W v i from ⟨k,fun c h => a ⟨c,h⟩⟩)];omega
     rw [if_neg k,if_neg (show ¬A i from fun t => k t.1),if_neg (show ¬free loc W v i from fun t => k t.1)];omega
 omega

def ins (W : P → C → Prop) (c : C) (i j : P) (a : C) := W j a ∨ j=i ∧ a=c
theorem insertDisplay {v : V} {c : C} {i : P} (d : Display loc R W)
 (n : ¬R (v,c)) (h : free loc W v i) :
 Display loc (addLeaf R (v,c)) (ins W c i) := by
 constructor
 · rintro j a (t|⟨rfl,rfl⟩)
   · exact .inl (d.hit j a t)
   exact .inr (Prod.ext h.1 rfl)
 · rintro y a (k|e)
   · obtain ⟨j,b,m⟩ := d.cover _ _ k
     exact ⟨j,b,.inl m⟩
   obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
   exact ⟨i,h.1,.inr ⟨rfl,rfl⟩⟩
 · rintro j a b (k|⟨rfl,rfl⟩) (l|⟨e,z⟩)
   · exact d.fn _ _ _ k l
   · subst j; exact False.elim (h.2 _ k)
   · exact False.elim (h.2 _ l)
   exact z.symm
 rintro j k a e (g|⟨rfl,rfl⟩) (l|⟨u,z⟩)
 · exact d.uniq j k a e g l
 · subst k;subst a; have m := d.hit _ _ g;rw [e,h.1] at m;contradiction
 · have m := d.hit _ _ l;rw [←e,h.1] at m;contradiction
 exact u.symm

theorem undo {v : V} {c : C} {i : P} (d : Display loc R W)
 (n : ¬R (v,c)) (h : free loc W v i) :
 (fun j a => ins W c i j a ∧ R (loc j,a))=W := by
 funext j a;apply propext
 refine ⟨?_,fun m => ⟨.inl m,d.hit _ _ m⟩⟩
 rintro ⟨k|⟨rfl,rfl⟩,m⟩
 · exact k
 rw [h.1] at m;contradiction

theorem removeDisplay {v : V} {c : C} (n : ¬R (v,c)) (d : Display loc (addLeaf R (v,c)) W) :
 ∃ U,Display loc R U ∧ ∃ i,free loc U v i ∧ ins U c i=W := by
 obtain ⟨i,e,k⟩ := d.cover v c (.inr rfl)
 let U := fun j a => W j a ∧ R (loc j,a)
 refine ⟨U,⟨fun _ _ t => t.2,?_,fun j a b t r => d.fn j a b t.1 r.1,
   fun j l a g t r => d.uniq j l a g t.1 r.1⟩,i,⟨e,?_⟩,?_⟩
 · intro y a m
   obtain ⟨j,g,h⟩ := d.cover y a (.inl m)
   exact ⟨j,g,h,by rw [g];exact m⟩
 · rintro a ⟨t,m⟩
   rw [e,d.fn i a c t k] at m;contradiction
 funext j a;apply propext
 constructor
 · rintro (t|⟨rfl,rfl⟩)
   · exact t.1
   exact k
 intro t
 rcases d.hit j a t with g|g
 · exact .inl ⟨t,g⟩
 obtain ⟨b,rfl⟩ := Prod.mk.inj g
 exact .inr ⟨d.uniq _ _ _ (b.trans e.symm) t k,rfl⟩
theorem portFormula (u : Universe V) (w : Universe C) (z : Universe P) (loc : P → V)
 (R : V × C → Prop) :
 Amount (Display loc R) (prod (fun v => fall (ports z loc v) (card w (fun c => R (v,c)))) u.xs) := by
 by_cases a : ∃ t,R t
 · obtain ⟨⟨v,c⟩,h⟩ := a
   let A := fun t => R t ∧ t≠(v,c)
   have n : ¬A (v,c) := fun k => k.2 rfl
   have eq : R=addLeaf A (v,c) := by
     funext t;apply propext
     by_cases k : t=(v,c)
     · subst t;exact iff_of_true h (.inr rfl)
     exact ⟨fun m => .inl ⟨m,k⟩,fun m => (m.resolve_right k).1⟩
   have ih := portFormula u w z loc A
   let f := fun B : V × C → Prop => fun i => fall (ports z loc i) (card w (fun j => B (i,j)))
   have pe : prod (f R) u.xs=prod (f A) u.xs*(ports z loc v-card w (fun j => A (v,j))) := by
     apply replaceProd _ u.nd _ _ v _ (u.all v)
     · have t : (fun j => R (v,j))=fun j => A (v,j) ∨ j=c := by
         rw [eq];simp [addLeaf]
       dsimp only [f];rw [t,plusPoint w _ c n,fall]
     intro i k
     have t : (fun j => R (i,j))=fun j => A (i,j) := by rw [eq];simp [addLeaf,k]
     dsimp only [f];rw [t]
   change Amount _ (prod (f R) u.xs)
   rw [pe,eq]
   apply fibres ih (fun U W => ∃ i,free loc U v i ∧ ins U c i=W)
   · intro U d
     rw [←freeCount w z d v]
     apply mapCount (filtered z (free loc U v)) (ins U c)
     · exact fun i k => ⟨i,k,rfl⟩
     · intro i j b g e
       have t := insertDisplay d n g
       exact t.uniq i j c (b.1.trans g.1.symm) (by rw [←e];exact .inr ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)
     exact fun _ h => h
   · rintro U W d b _ ⟨i,k,rfl⟩ ⟨j,t,e⟩
     have g := undo b n t
     rw [e,undo d n k] at g;exact g
   intro W;constructor
   · exact removeDisplay n
   rintro ⟨U,d,i,k,rfl⟩;exact insertDisplay d n k
 rw [oneProd]
 · apply unit _ (fun _ _ => False)
   · exact ⟨fun _ _ t => False.elim t,fun i c h => False.elim (a ⟨(i,c),h⟩),
       fun _ _ _ h => False.elim h,fun _ _ _ _ h => False.elim h⟩
   intro W d;funext i c;apply propext
   exact iff_false_intro (fun h => a ⟨_,d.hit i c h⟩)
 intro v _
 rw [empty w (p:=fun j => R (v,j)) (fun j k => a ⟨_,k⟩)];rfl
termination_by card (grid u w) R
decreasing_by exact strict ((grid u w).all (v,c)) (fun _ k => k.1) n h
end EnumTree
