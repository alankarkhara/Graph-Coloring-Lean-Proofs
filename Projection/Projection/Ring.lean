import TransferResult
namespace Ring
open Census Width Minimal Transfer Projection Classical
variable {n : Nat} {C P V : Type}
def edge (i j : Fin n) :=
 i.val+1=j.val ∨ j.val+1=i.val ∨ i.val+1=n ∧ j.val=0 ∨ j.val+1=n ∧ i.val=0
theorem sym {i j : Fin n} (e : edge i j) : edge j i := by unfold edge at *;omega
theorem loop (h : 3≤n) (i : Fin n) : ¬edge i i := by unfold edge;omega
def nextV (i : Fin n) : Fin n := ⟨if i.val+1=n then 0 else i.val+1,by split <;> omega⟩
theorem nextEdge (i : Fin n) : edge i (nextV i) := by unfold edge nextV;dsimp;split <;> omega
theorem nextInj (i j : Fin n) (h : nextV i=nextV j) : i=j := by
 have e := congrArg Fin.val h
 apply Fin.ext;unfold nextV at e;dsimp at e;split at e <;> split at e <;> omega
noncomputable def load (z : Universe P) (loc : P → V) (S : P → Prop) (i : V) :=
 card z (fun p => S p ∧ loc p=i)
theorem tally (u : Universe V) (z : Universe P) (loc : P → V) (S : P → Prop) :
 card z S=mass (load z loc S) u.xs := by
 let R := fun t : V × P => S t.2 ∧ loc t.2=t.1
 have e : card z S=card (grid u z) R := by
   apply Nat.le_antisymm
   · exact compare _ _ (fun i => ⟨(loc i.val,i.val),i.property,rfl⟩)
       (fun _ _ h => Subtype.ext (congrArg (fun t => t.val.2) h))
   apply compare _ _ (fun t => ⟨t.val.2,t.property.1⟩)
   intro a b h
   have g : a.val.2=b.val.2 := congrArg Subtype.val h
   exact Subtype.ext (Prod.ext (a.property.2.symm.trans ((congrArg loc g).trans b.property.2)) g)
 rw [e,pairCount];rfl
theorem balance (l : List V) (f : V → Nat) (d : Nat) (h : ∀ i,f i≤d+1) :
 mass f l+number l (fun v => f v<d) ≤ l.length*d+number l (fun v => d<f v)
   := by
 induction l with
 | nil => simp [mass,number]
 | cons x l ih => have := h x;rw [mass,step,step,List.length_cons,Nat.succ_mul];split <;> split <;> omega
variable {z : Universe P} {loc : P → Fin n} {x : P → C} {S : P → Prop}
def fixed (loc : P → Fin n) (x : P → C) (S : P → Prop) (i : Fin n) (a : C) :=
 ∀ b,avail loc x S i b ↔ b=a
theorem chooseFixed (w : Universe C) (z : Universe P) (q : 3≤w.xs.length)
 (p : Prime edge loc x S) (i : Fin n) (b : ports z loc i=w.xs.length-1)
 (h : w.xs.length-2<load z loc S i) : ∃ a,fixed loc x S i a := by
 have d (j k) (sj : S j) (sk : S k) (e : loc j=loc k) (g : x j=x k) : j=k := by
   apply byContradiction;intro m
   obtain ⟨f,l,r⟩ := p.2 k sk
   apply p.1;refine ⟨f,?_,r⟩
   rintro v _ t a rfl o
   by_cases u : t=k
   · subst t;exact l _ trivial j ⟨sj,m⟩ e (g.trans o)
   exact l _ trivial t ⟨a,u⟩ rfl o
 have le : load z loc S i≤card w (fun c => ¬avail loc x S i c) := by
   apply compare z w (fun j => ⟨x j.val,fun k => k j.val j.property.1 j.property.2 rfl⟩)
   exact fun j k e => Subtype.ext (d _ _ j.property.1 k.property.1 (j.property.2.trans k.property.2.symm) (congrArg Subtype.val e))
 have up : card w (fun c => ¬avail loc x S i c)≤ports z loc i := by
   let f := fun c : Subtype (fun c => ¬avail loc x S i c) => missing c.property
   apply compare w z (fun c => ⟨choose (f c),(choose_spec (f c)).2.1⟩)
   intro a b e
   exact Subtype.ext ((choose_spec (f a)).2.2.symm.trans
     ((congrArg x (congrArg Subtype.val e)).trans (choose_spec (f b)).2.2))
 have g := compl w (avail loc x S i)
 obtain ⟨a,k⟩ := (pos w (avail loc x S i)).mp (by omega)
 refine ⟨a,fun t => ⟨?_,fun e => e.symm ▸ k⟩⟩
 intro l
 apply byContradiction;intro m
 have j : card w (fun c => c=a)<card w (avail loc x S i) :=
   strict (w.all t) (fun _ e => e.symm ▸ k) m l
 rw [unique w (p:=fun c => c=a) a rfl (fun _ e => e)] at j;omega
theorem adjacent (hn : 3≤n) (z : Universe P) (p : Prime edge loc x S)
 {i j : Fin n} (e : edge i j) {a b : C} (l : fixed loc x S i a) (r : fixed loc x S j b) :
 card z S≤ports z loc i+ports z loc j := by
 have ne : i≠j := fun g => loop hn i (g.symm ▸ e)
 have eq : a=b := by
   apply byContradiction;intro m
   obtain ⟨k,t,d,o⟩ := missing (loc:=loc) (x:=x) (S:=S) (v:=i) (c:=b) (fun g => m ((l b).mp g).symm)
   obtain ⟨f,h,u⟩ := p.2 k t
   have g : f j=b := (r _).mp (fun v s z => h _ trivial v ⟨s,fun y => ne (d.symm.trans (y ▸ z))⟩ z)
   apply p.1;refine ⟨f,?_,u⟩
   rintro v _ m s rfl k'
   by_cases a : m=k
   · subst m;rw [d] at k';exact u i j trivial trivial e (k'.symm.trans (o.trans g.symm))
   exact h _ trivial m ⟨s,a⟩ rfl k'
 have all (k) (t : S k) : loc k=i ∨ loc k=j := by
   apply byContradiction;intro m
   obtain ⟨f,h,u⟩ := p.2 k t
   have g : f i=a := (l _).mp (fun v s z => h _ trivial v ⟨s,fun y => m (.inl (y ▸ z))⟩ z)
   have d : f j=b := (r _).mp (fun v s z => h _ trivial v ⟨s,fun y => m (.inr (y ▸ z))⟩ z)
   exact u i j trivial trivial e (g.trans (eq.trans d.symm))
 unfold ports card
 generalize z.xs=xs
 induction xs with
 | nil => exact Nat.le_refl _
 | cons v xs ih =>
   rw [step,step,step]
   by_cases h : S v
   · rw [if_pos h];rcases all v h with e|e
     · rw [if_pos e];omega
     rw [if_pos e];omega
   rw [if_neg h];omega
theorem glue (p : Prime edge loc x S) {i j : Fin n} (o : i.val<j.val) (e : ¬edge i j)
 {a b : C} (l : fixed loc x S i a) (r : fixed loc x S j b)
 {v w : P} (sv : S v) (sw : S w) (hv : loc v=nextV i) (hw : loc w=nextV j) : False := by
 let A := fun k : Fin n => i.val<k.val ∧ k.val<j.val
 have inV : A (loc v) := by rw [hv];dsimp [A,nextV];unfold edge at e;split <;> omega
 have outW : ¬A (loc w) ∧ loc w≠i ∧ loc w≠j := by
   rw [hw];have g : (nextV j).val=if j.val+1=n then 0 else j.val+1 := rfl
   dsimp only [A];unfold edge at e;split at g <;> omega
 obtain ⟨f,h,t⟩ := p.2 v sv
 obtain ⟨g,k,u⟩ := p.2 w sw
 have same (y) (d : y=i ∨ y=j) : f y=g y := by
   have c : avail loc x S y (f y) := fun m s b => h _ trivial m ⟨s,by intro z;subst m;dsimp only [A] at inV;omega⟩ b
   have m : avail loc x S y (g y) := fun m s b => k _ trivial m ⟨s,by intro z;subst m;omega⟩ b
   rcases d with rfl|rfl
   · exact ((l _).mp c).trans ((l _).mp m).symm
   exact ((r _).mp c).trans ((r _).mp m).symm
 let F := fun y => if A y then g y else f y
 have cross (y z) (a : A y) (b : ¬A z) (d : edge y z) : F y≠F z := by
   have eq : z=i ∨ z=j := by dsimp only [A] at *;unfold edge at d;omega
   simp only [F,if_pos a,if_neg b,same z eq]
   exact u y z trivial trivial d
 apply p.1;refine ⟨F,?_,?_⟩
 · rintro y _ m s rfl
   dsimp only [F];split
   · rename_i a;exact k _ trivial m ⟨s,fun b => outW.1 (b ▸ a)⟩ rfl
   rename_i a;exact h _ trivial m ⟨s,fun b => a (b.symm ▸ inV)⟩ rfl
 intro y z _ _ d
 by_cases a : A y <;> by_cases b : A z
 · simpa only [F,if_pos a,if_pos b] using u y z trivial trivial d
 · exact cross _ _ a b d
 · exact Ne.symm (cross _ _ b a (sym d))
 simpa only [F,if_neg a,if_neg b] using t y z trivial trivial d
theorem low (w : Universe C) (z : Universe P) (_p : Prime edge loc x S) (q : 3≤w.xs.length)
 (_orig : ∀ i,ports z loc i=w.xs.length-1)
 (pair : ∀ i j,edge i j → w.xs.length-2<load z loc S i → w.xs.length-2<load z loc S j → False)
 (i : Fin n) {a : C} (_h : fixed loc x S i a) (j : Fin n) (e : edge i j)
 (f : w.xs.length-2<load z loc S i) :
 ∃ b,avail loc x S j b ∧ b≠a := by
 have b := Nat.le_of_not_lt (pair i j e f)
 have up : card w (fun c => ¬avail loc x S j c)≤load z loc S j := by
   let g := fun c : Subtype (fun c => ¬avail loc x S j c) => missing c.property
   apply compare w z (fun c => ⟨choose (g c),(choose_spec (g c)).1,(choose_spec (g c)).2.1⟩)
   intro a b e
   exact Subtype.ext ((choose_spec (g a)).2.2.symm.trans
     ((congrArg x (congrArg Subtype.val e)).trans (choose_spec (g b)).2.2))
 apply byContradiction;intro no
 have t : card w (avail loc x S j)≤card w (fun v => v=a) :=
   mono (fun v m => byContradiction fun k => no ⟨v,m,k⟩)
 rw [unique w (p:=fun v => v=a) a rfl (fun _ k => k)] at t
 have := compl w (avail loc x S j);omega

theorem tri (hn : n=3) (w : Universe C) (z : Universe P) (p : Prime edge loc x S) (q : 3≤w.xs.length)
 (orig : ∀ i,ports z loc i=w.xs.length-1)
 (pair : ∀ i j,edge i j → w.xs.length-2<load z loc S i → w.xs.length-2<load z loc S j → False)
 (i : Fin n) (f : w.xs.length-2<load z loc S i) : False := by
 obtain ⟨a,h⟩ := chooseFixed w z q p i (orig i) f
 let j := nextV i
 let k := nextV j
 have t : j.val=if i.val+1=n then 0 else i.val+1 := rfl
 have m : k.val=if j.val+1=n then 0 else j.val+1 := rfl
 have g : i≠j ∧ i≠k ∧ j≠k ∧ edge i j ∧ edge i k ∧ edge j k ∧ ∀ v : Fin n,v=i ∨ v=j ∨ v=k := by
   unfold edge;split at t <;> split at m <;> (refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩;intro v;omega)
 obtain ⟨ij,ik,jk,e,l,r,all⟩ := g
 obtain ⟨b,u,ba⟩ := low w z p q orig pair i h j e f
 obtain ⟨c,v,ca⟩ := low w z p q orig pair i h k l f
 have eq (s d) (y : avail loc x S j s) (o : avail loc x S k d) (sa : s≠a) (da : d≠a) : s=d := by
   apply byContradiction;intro sd
   apply p.1
   let G := fun v => if v=i then a else if v=j then s else d
   refine ⟨G,?_,?_⟩
   · intro v _;rcases all v with z|z|z
     · rw [z];simpa [G] using (h _).mpr rfl
     · rw [z];simpa [G,Ne.symm ij] using y
     rw [z];simpa [G,Ne.symm ik,Ne.symm jk] using o
   intro v w _ _ b
   have ne : v≠w := fun z => loop (by omega) v (z.symm ▸ b)
   rcases all v with z|z|z <;> rcases all w with z'|z'|z' <;>
     simp_all only [G,if_pos,if_neg,Ne.symm ij,Ne.symm ik,Ne.symm jk,ne_eq] <;> first | contradiction | exact Ne.symm sa | exact sa | exact da | exact Ne.symm da | exact sd | exact Ne.symm sd
 have cb := eq b c u v ba ca
 obtain ⟨d,o,di,db⟩ := missing (loc:=loc) (x:=x) (S:=S) (v:=i) (c:=b) (fun t => ba ((h _).mp t))
 obtain ⟨G,H,J⟩ := p.2 d o
 have stay (v) (n : i≠v) : avail loc x S v (G v) :=
   fun m s l => H _ trivial m ⟨s,fun t => n (di.symm.trans (t ▸ l))⟩ l
 have gi : G i=b := by
   apply byContradiction;intro ne
   apply p.1;refine ⟨G,?_,J⟩
   rintro v _ t s rfl a
   by_cases z : t=d
   · subst t;rw [di] at a;exact ne (a.symm.trans db)
   exact H _ trivial t ⟨s,z⟩ rfl a
 have gj : G j=a := byContradiction fun t => J i j trivial trivial e
   (gi.trans (cb.trans (eq _ _ (stay j ij) v t ca).symm))
 have gk : G k=a := byContradiction fun t => J i k trivial trivial l
   (gi.trans (eq _ _ u (stay k ik) ba t))
 exact J j k trivial trivial r (gj.trans gk.symm)
def target (n q : Nat) := if n=3 then max (2*(q-1)) (3*(q-2)) else n*(q-2)+1

theorem primeBound (u : Universe (Fin n)) (len : u.xs.length=n) (hn : 3≤n)
 (w : Universe C) (z : Universe P) (q : 3≤w.xs.length)
 (orig : ∀ i,ports z loc i=w.xs.length-1) (p : Prime edge loc x S) :
 card z S≤target n w.xs.length := by
 let d := w.xs.length-2
 let f := load z loc S
 have cap (i) : f i≤d+1 := by
   have h : f i≤ports z loc i := mono (fun _ h => h.2)
   rw [orig] at h;dsimp [d];omega
 by_cases close : ∃ i j,edge i j ∧ d<f i ∧ d<f j
 · obtain ⟨i,j,e,a,b⟩ := close
   obtain ⟨_,l⟩ := chooseFixed w z q p i (orig i) a
   obtain ⟨_,r⟩ := chooseFixed w z q p j (orig j) b
   have g := adjacent hn z p e l r
   rw [orig,orig] at g
   have := Nat.mul_le_mul_right (w.xs.length-2) hn
   unfold target;split <;> omega
 have pair : ∀ i j,edge i j → d<f i → d<f j → False := fun i j e a b => close ⟨i,j,e,a,b⟩
 have g := balance u.xs f d cap
 rw [len] at g
 rw [tally u z]
 change mass f u.xs≤_
 unfold target;split
 · rename_i h
   have a : card u (fun i => d<f i)=0 := empty u (tri h w z p q orig pair)
   unfold card at a
   have eq : n*d=3*d := congrArg (fun i => i*d) h
   change mass f u.xs≤max _ (3*d);omega
 let B := fun i => d<f i ∧ f (nextV i)=0
 have h : card u B≤card u (fun i => f i<d) := by
   have t : 0<d := by dsimp [d];omega
   exact compare u u (fun i => ⟨nextV i.val,by rw [i.property.2];exact t⟩)
     (fun i j e => Subtype.ext (nextInj _ _ (congrArg Subtype.val e)))
 have one (i j) (a : d<f i) (b : d<f j) (m : f (nextV i)≠0) (k : f (nextV j)≠0)
     (o : i.val<j.val) : False := by
   obtain ⟨_,l⟩ := chooseFixed w z q p i (orig i) a
   obtain ⟨_,r⟩ := chooseFixed w z q p j (orig j) b
   obtain ⟨v,s,e⟩ := (pos z (fun v => S v ∧ loc v=nextV i)).mp (Nat.pos_of_ne_zero m)
   obtain ⟨t,y,c⟩ := (pos z (fun v => S v ∧ loc v=nextV j)).mp (Nat.pos_of_ne_zero k)
   exact glue p o (fun e => pair i j e a b) l r s y e c
 have b : card u (fun i => d<f i)≤card u B+1 := by
   by_cases a : ∃ i,d<f i ∧ f (nextV i)≠0
   · obtain ⟨i,b,m⟩ := a
     apply single u.nd i;intro j c
     by_cases k : f (nextV j)=0
     · exact .inl ⟨c,k⟩
     have h1 : ¬i.val<j.val := one i j b c m k
     have h2 : ¬j.val<i.val := one j i c b k m
     right;omega
   apply Nat.le_trans _ (Nat.le_succ _)
   exact mono (fun j c => ⟨c,byContradiction fun k => a ⟨j,c,k⟩⟩)
 unfold card at h b
 change mass f u.xs≤n*d+1;omega

theorem upper (u : Universe (Fin n)) (len : u.xs.length=n) (hn : 3≤n)
 (w : Universe C) (z : Universe P) (q : 3≤w.xs.length)
 (orig : ∀ i,ports z loc i=w.xs.length-1) :
 express (relation edge loc : (P → C) → Prop) (small (target n w.xs.length)) := by
 apply (witness _ _).mpr
 intro x bad
 obtain ⟨S,_,p⟩ := primeSub (E:=edge) (loc:=loc) (x:=x) (S:=fun _ => True) z (by
   rintro ⟨g,l,e⟩;exact bad ⟨g,fun v t i => l v t i trivial,e⟩)
 refine ⟨S,(bound z _ _).mpr (primeBound u len hn w z q orig p),?_⟩
 exact fun y h a => p.1 ((completion (palette w q).2).mpr ⟨y,h,a⟩)
end Ring
