import Slots
namespace Slots
open Census Width Transfer Extremal Classical
abbrev Addr := List Nat
def Link (x y : Addr) := (∃ i,x=i::y) ∨ ∃ i,y=i::x
def below (r x : Addr) := ∃ a : Addr,x=a++r
theorem stepBelow {r x y : Addr} (h : below r x) (e : Link x y) :
 below r y ∨ (x=r ∧ ∃ i,r=i::y) := by
 obtain ⟨a,rfl⟩ := h
 rcases e with ⟨i,k⟩|⟨i,rfl⟩
 · cases a with
   | nil => exact .inr ⟨rfl,i,k⟩
   | cons j l => exact .inl ⟨l,(List.cons.inj k).2.symm⟩
 exact .inl ⟨i::a,rfl⟩
theorem short {r x : Addr} (h : below r x) (a : x.length≤r.length) : x=r := by
 obtain ⟨l,rfl⟩ := h
 cases l with
 | nil => rfl
 | cons => simp at a;omega
theorem addressTree : Tree Link := by
 have sym : ∀ x y,Link x y → Link y x := fun _ _ e => e.symm
 refine ⟨sym,?_,?_,?_⟩
 · rintro x (⟨i,e⟩|⟨i,e⟩) <;> have := congrArg List.length e <;> simp at this
 · have down (r b : Addr) (i : Nat) (p : Minimal.Away Link r (i::r) b) : below (i::r) b := by
     induction p with
     | start => exact ⟨[],rfl⟩
     | step _ e ne ih =>
       rcases stepBelow ih e with a|⟨_,j,k⟩
       · exact a
       exact False.elim (ne (List.cons.inj k).2.symm)
   have len (r a : Addr) (e : Link r a) : a.length≤r.length+1 := by
     rcases e with ⟨i,rfl⟩|⟨i,rfl⟩ <;> simp <;> omega
   intro r a b e g w
   rcases e with ⟨i,h⟩|⟨i,rfl⟩
   · rcases g with ⟨j,k⟩|⟨j,rfl⟩
     · exact (List.cons.inj (h.symm.trans k)).2
     exact short (down r a j (Minimal.transfer sym w (.start (by simp)))) (len r a (.inl ⟨i,h⟩))
   exact (short (down r b i w) (len r b g)).symm
 intro S a b
 have go (P : Addr → Prop) (h : ∃ x,P x) (n : ¬P []) : ∃ x y,P x ∧ ¬P y ∧ Link x y := by
   obtain ⟨x,h⟩ := h
   induction x with
   | nil => exact False.elim (n h)
   | cons i l ih =>
     by_cases k : P l
     · exact ih k
     exact ⟨_,_,h,k,.inl ⟨i,rfl⟩⟩
 by_cases k : S []
 · obtain ⟨x,y,u,v,e⟩ := go (fun z => ¬S z) b (fun h => h k)
   exact ⟨y,x,byContradiction v,u,sym _ _ e⟩
 exact go S a k

def mem : Host 2 → Addr → Addr → Prop
 | .nil,_,_ => False
 | .node t,r,v => v=r ∨ ∃ i,i<3 ∧ mem (t i) (i::r) v
theorem under (t : Host 2) (r v : Addr) (h : mem t r v) : below r v ∧ mem t r r := by
 induction t generalizing r with
 | nil => contradiction
 | node t ih =>
   refine ⟨?_,.inl rfl⟩
   rcases h with e|⟨i,_,a⟩
   · exact ⟨[],e⟩
   obtain ⟨l,rfl⟩ := (ih i _ a).1
   exact ⟨l++[i],by simp⟩
theorem diff {r v : Addr} {i : Nat} (h : below (i::r) v) : v≠r := by
 obtain ⟨l,rfl⟩ := h
 intro e;have := congrArg List.length e;simp at this;omega
theorem same {r v : Addr} {i j : Nat} (a : below (i::r) v) (b : below (j::r) v) : i=j := by
 obtain ⟨l,rfl⟩ := a
 obtain ⟨m,e⟩ := b
 have := congrArg List.length e
 simp only [List.length_append,List.length_cons] at this
 exact (List.cons.inj (List.append_inj_right e (by omega))).1
theorem route (t : Host 2) (r v : Addr) (h : mem t r v) :
 Width.Walk Link (mem t r) r v := by
 induction t generalizing r v with
 | nil => contradiction
 | node t ih =>
   rcases h with e|⟨i,l,a⟩
   · subst v;exact .refl (.inl rfl)
   have w := ih i _ _ a
   clear a
   induction w with
   | refl k => exact .edge (.refl (.inl rfl)) (.inr ⟨i,rfl⟩) (.inr ⟨i,l,k⟩)
   | edge _ e k g => exact .edge g e (.inr ⟨i,l,k⟩)
theorem finite (t : Host 2) (r : Addr) : ∃ l : List Addr,∀ v,mem t r v → v∈l := by
 induction t generalizing r with
 | nil => exact ⟨[],fun _ h => False.elim h⟩
 | node t ih =>
   let L := fun i => choose (ih i (i::r))
   refine ⟨r::([0,1,2].bind L),?_⟩
   rintro v (e|⟨i,h,a⟩)
   · exact List.mem_cons.mpr (.inl e)
   apply List.mem_cons_of_mem
   exact List.mem_bind.mpr ⟨i,by simp;omega,choose_spec (ih i (i::r)) v a⟩
theorem dedup (l : List Addr) : ∃ m : List Addr,m.Nodup ∧ ∀ v,v∈l → v∈m := by
 induction l with
 | nil => exact ⟨[],by simp⟩
 | cons x l ih =>
   obtain ⟨m,d,a⟩ := ih
   by_cases h : x∈m
   · exact ⟨m,d,fun v b => (List.mem_cons.mp b).elim (fun e => e.symm ▸ h) (a v)⟩
   exact ⟨x::m,List.nodup_cons.mpr ⟨h,d⟩,fun v b => List.mem_cons.mpr ((List.mem_cons.mp b).imp id (a v))⟩

inductive Model {V : Type} (E : V → V → Prop) : (V → Prop) → V → Host 2 → Prop where
 | nil {D r} (h : ∀ v,¬D v) : Model E D r .nil
 | node {D r c S t} (f : Fan E D r c S) (k : ∀ i,i<3 → Model E (S i) (c i) (t i)) :
     Model E D r (.node t)

variable {F : Addr → Prop}
def set (F : Addr → Prop) (t : Host 2) (r : Addr) (x : Subtype F) := mem t r x.val
theorem restrict {D : Addr → Prop} (s : ∀ v,D v → F v) (a b : Subtype F)
 (w : Width.Walk Link D a.val b.val) :
 Width.Walk (subE Link F) (fun x => D x.val) a b := by
 have go (v : Addr) (p : Width.Walk Link D a.val v) :
     ∀ h : F v,Width.Walk (subE Link F) (fun x => D x.val) a ⟨v,h⟩ := by
   induction p with
   | refl k => exact fun _ => .refl k
   | @edge i j p e k ih => exact fun _ => .edge (ih (s i (ends p))) e k
 exact go _ w b.property
theorem model (t : Host 2) (r : Subtype F) (s : ∀ v,mem t r.val v → F v) :
 Model (subE Link F) (set F t r.val) r t := by
 induction t generalizing r with
 | nil => exact .nil (fun _ => id)
 | node t ih =>
   let S := fun i => set F (t i) (i::r.val)
   let c := fun i => if h : F (i::r.val) then (⟨i::r.val,h⟩ : Subtype F) else r
   have sub (i) (l : i<3) (v) (a : mem (t i) (i::r.val) v) : F v :=
     s v (.inr ⟨i,l,a⟩)
   let B := fun i v => i<3 ∧ S i v
   have val (i v) (a : B i v) : (c i).val=i::r.val := by
     simp only [c,dif_pos (sub i a.1 _ (under _ _ _ a.2).2)]
   have no (i v) (a : B i v) : v≠r := fun e =>
     diff (under _ _ _ a.2).1 (congrArg Subtype.val e)
   have sep (i j v) (a : B i v) (b : B j v) : i=j :=
     same (under _ _ _ a.2).1 (under _ _ _ b.2).1
   refine .node (c:=c) (S:=B) ⟨.inl rfl,?_,fun i v a => ⟨.inr ⟨i,a.1,a.2⟩,no i v a⟩,
     sep,?_,?_,?_⟩ ?_
   · rintro v (e|⟨i,l,a⟩)
     · exact .inl (Subtype.ext e)
     exact .inr ⟨i,l,l,a⟩
   · intro i v w a b
     have eq : B i=S i := funext fun _ => propext ⟨And.right,fun m => ⟨a.1,m⟩⟩
     rw [eq]
     exact restrict (sub i a.1) v w (concat (flip addressTree (route _ _ _ a.2)) (route _ _ _ b.2))
   · intro i v a
     refine ⟨⟨a.1,?_⟩,.inr ⟨i,val i v a⟩⟩
     change mem _ _ (c i).val
     rw [val i v a];exact (under _ _ _ a.2).2
   · intro i v w a b e
     rcases stepBelow (under _ _ _ a.2).1 e with g|⟨k,j,h⟩
     · rcases b with z|⟨j,l,m⟩
       · exact False.elim (diff g z)
       have eq := same g (under _ _ _ m).1
       subst j;exact .inl ⟨l,m⟩
     exact .inr ⟨Subtype.ext (List.cons.inj h).2.symm,Subtype.ext (k.trans (val i v a).symm)⟩
   intro i l
   by_cases h : F (i::r.val)
   · have eq : B i=set F (t i) (c i).val := by
       simp only [c,dif_pos h]
       exact funext fun _ => propext ⟨And.right,fun m => ⟨l,m⟩⟩
     rw [eq]
     apply ih
     simp only [c,dif_pos h];exact sub i l
   cases e : t i with
   | nil =>
     apply Model.nil
     intro v a
     have z : mem (t i) (i::r.val) v.val := a.2
     rw [e] at z;exact z
   | node g => exact False.elim (h (sub i l _ (by rw [e];exact .inl rfl)))
end Slots
