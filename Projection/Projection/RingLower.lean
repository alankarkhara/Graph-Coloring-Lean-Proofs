import Ring
namespace Ring
open Census Width Minimal Transfer Projection Classical
variable {n k : Nat} {C P : Type} {loc : P → Fin n}
def pair (a b c : C) := c=a ∨ c=b
theorem two (w : Universe C) {a b : C} (h : a≠b) : card w (pair a b)=2 := by
 unfold pair
 rw [plusPoint w (fun c => c=a) b (Ne.symm h),unique w (p:=fun c => c=a) a rfl (fun _ e => e)]
theorem one (w : Universe C) (a : C) : card w (fun c => c=a)=1 := unique w a rfl (fun _ h => h)
def proper (g : Fin n → C) := ∀ i j, edge i j → g i≠g j
def blocked (L : Fin n → C → Prop) := ∀ g,proper g → (∀ i,L i (g i)) → False
theorem test (w : Universe C) (z : Universe P) (q : 3≤w.xs.length)
 (orig : ∀ i,ports z loc i=w.xs.length-1)
 (ex : express (relation edge loc : (P → C) → Prop) (small k))
 (L : Fin n → C → Prop) (size : ∀ i,1≤card w (L i) ∧ card w (L i)≤2)
 (bad : blocked L) :
 ∃ B : Fin n → C → Prop,blocked B ∧ (∀ i c,L i c → B i c) ∧
 ∃ S : P → Prop,card z S≤k ∧ ∀ i,w.xs.length≤load z loc S i+card w (B i) := by
 obtain ⟨⟨a,_⟩,rich⟩ := palette w q
 have pick (v) : ∃ f : P → C,∀ c,¬L v c ↔ ∃ i,loc i=v ∧ f i=c := by
   have g := orig v;unfold ports at g
   have := compl w (L v);have := size v
   apply display w z a <;> intros <;> omega
 let x := fun i => choose (pick (loc i)) i
 have e : lists loc x=L := by
   funext v c;apply propext
   constructor
   · intro h;apply byContradiction;intro m
     obtain ⟨i,b,d⟩ := (choose_spec (pick v) c).mp m
     exact h i b (by dsimp [x];rw [b];exact d)
   rintro h i rfl g;exact (choose_spec (pick (loc i)) c).mpr ⟨i,rfl,g⟩ h
 have no : ¬relation edge loc x := by
   rintro ⟨g,h,b⟩
   rw [e] at h;exact bad g (fun i j => b i j trivial trivial) (fun i => h i trivial)
 obtain ⟨S,s,t⟩ := (witness _ _).mp ex x no
 refine ⟨avail loc x S,?_,?_,S,(bound z _ _).mp s,?_⟩
 · intro g b l
   obtain ⟨y,r,h⟩ := (completion (loc:=loc) (x:=x) (S:=S) (E:=edge) rich).mp
     ⟨g,fun i _ => l i,fun i j _ _ => b i j⟩
   exact t y r h
 · rw [←e];exact fun i c h p _ => h p
 intro j
 have b : card w (fun c => ¬avail loc x S j c)≤load z loc S j := by
   let g := fun c : Subtype (fun c => ¬avail loc x S j c) => missing c.property
   apply compare w z (fun c => ⟨choose (g c),(choose_spec (g c)).1,(choose_spec (g c)).2.1⟩)
   intro a b e
   exact Subtype.ext ((choose_spec (g a)).2.2.symm.trans
     ((congrArg x (congrArg Subtype.val e)).trans (choose_spec (g b)).2.2))
 have := compl w (avail loc x S j);omega

theorem massFloor {V : Type} (f : V → Nat) (d : Nat) (h : ∀ i,d≤f i) (xs : List V) :
 xs.length*d+number xs (fun i => d<f i)≤mass f xs := by
 induction xs with
 | nil => simp [number,mass]
 | cons x xs ih =>
   have := h x
   rw [List.length_cons,Nat.succ_mul,step,mass];split <;> omega

theorem labels (h : 4≤n) (a b c : C) (ab : a≠b) (ca : c≠a) (cb : c≠b) :
 ∃ t : Nat → C,t 0=b ∧ t 1=a ∧ t (n-2)=c ∧ t (n-1)=b ∧ t n=a ∧
 ∀ i,i<n → t i≠t (i+1) := by
 let t := fun i : Nat => if i=n-2 then c else if i=n-1 then b else if i=n then a else if i%2=0 then b else a
 refine ⟨t,?_,?_,?_,?_,?_,?_⟩
 · simp [t,show 0≠n-2 by omega,show 0≠n-1 by omega,show 0≠n by omega]
 · simp [t,show 1≠n-2 by omega,show 1≠n-1 by omega,show 1≠n by omega]
 · simp [t]
 · simp [t,show n-1≠n-2 by omega]
 · simp [t,show n≠n-2 by omega,show n≠n-1 by omega]
 intro i l
 dsimp only [t]
 repeat' first | assumption | exact Ne.symm ca | exact Ne.symm cb | exact Ne.symm ab | omega | split

def path (n : Nat) (t : Nat → C) (i : Fin n) (v : C) :=
 (0<i.val ∧ v=t i.val) ∨ (i.val+1<n ∧ v=t (i.val+1))
theorem chain {g : Fin n → C}
 (h : ∀ i j : Fin n,i.val+1=j.val → g i≠g j)
 (b : ∀ i j : Fin n,i.val=0 → j.val+1=n → g i≠g j) : proper g := by
 rintro i j (e|e|⟨l,r⟩|⟨l,r⟩)
 · exact h i j e
 · exact Ne.symm (h j i e)
 · exact Ne.symm (b j i r l)
 exact b i j r l
theorem fails (hn : 4≤n) (t : Nat → C) : blocked (path n t) := by
 intro g p l
 let rec go (i : Fin n) : i.val+1<n ∧ g i=t (i.val+1) := by
   rcases l i with ⟨a,e⟩|h
   · let j : Fin n := ⟨i.val-1,by omega⟩
     have k : j.val+1=i.val := by dsimp [j];omega
     have m := (go j).2
     rw [k] at m
     exact False.elim (p j i (.inl k) (m.trans e.symm))
   exact h
 termination_by i.val
 decreasing_by omega
 have b := (go ⟨n-1,by omega⟩).1
 dsimp at b;omega
theorem repair (hn : 4≤n) (t : Nat → C) (e : ∀ i,i<n → t i≠t (i+1))
 (s : t 1=t n) (r : t (n-1)=t 0)
 (B : Fin n → C → Prop) (b : blocked B) (sub : ∀ i c,path n t i c → B i c)
 (i : Fin n) (d : C) (h : B i d) : pair (t i.val) (t (i.val+1)) d := by
 apply byContradiction;intro no
 have l : d≠t i.val := fun k => no (.inl k)
 have m : d≠t (i.val+1) := fun k => no (.inr k)
 let g := fun j : Fin n => if j.val<i.val then t (j.val+1) else if j=i then d else t j.val
 apply b g
 · apply chain
   · intro j k o
     dsimp only [g]
     split
     · split
       · rw [o];exact e _ k.isLt
       split
       · rename_i z;rw [o,z];exact Ne.symm l
       omega
     split
     · rename_i z;subst j;rw [if_neg (by omega),if_neg (by omega),←o];exact m
     rw [if_neg (by omega),if_neg (by omega),←o];exact e _ j.isLt
   intro j k a z
   have c : k.val=n-1 := by omega
   have f := e 0 (by omega)
   by_cases y : j=i
   · subst j;rw [a] at l
     dsimp only [g];rw [if_neg (by omega),if_pos rfl,if_neg (by omega),if_neg (by omega),c,r];exact l
   by_cases u : k=i
   · subst k;rw [z] at m
     dsimp only [g];rw [if_pos (by omega),if_neg (by omega),if_pos rfl,a,s];exact Ne.symm m
   dsimp only [g];rw [if_pos (by omega),if_neg (by omega),if_neg u,a,c,r];exact Ne.symm f
 intro j
 dsimp only [g];split
 · exact sub _ _ (.inr ⟨by omega,rfl⟩)
 split
 · rename_i k;subst j;exact h
 exact sub _ _ (.inl ⟨by omega,rfl⟩)

theorem swapEnds (hn : 4≤n) (t : Nat → C) (e : ∀ i,i<n → t i≠t (i+1))
 (s : t 1=t n) (r : t (n-2)≠t n)
 (B : Fin n → C → Prop) (b : blocked B) :
 ∃ i c,pair (t i.val) (t (i.val+1)) c ∧ ¬B i c := by
 apply byContradiction;intro no
 let g := fun j : Fin n => if j.val+1=n then t n else t j.val
 apply b g
 · apply chain
   · intro i j o
     dsimp only [g];rw [if_neg (by omega)];split
     · rw [show i.val=n-2 by omega];exact r
     rw [←o];exact e _ i.isLt
   intro i j a z
   dsimp only [g];rw [if_neg (by omega),if_pos z,a,←s];exact e 0 (by omega)
 intro i;apply byContradiction;intro k
 apply no;refine ⟨i,g i,?_,k⟩
 dsimp only [g];split
 · rename_i o;right;rw [o]
 exact .inl rfl

theorem longLower (u : Universe (Fin n)) (len : u.xs.length=n) (hn : 4≤n)
 (w : Universe C) (z : Universe P) (q : 3≤w.xs.length)
 (orig : ∀ i,ports z loc i=w.xs.length-1)
 (ex : express (relation edge loc : (P → C) → Prop) (small k)) :
 n*(w.xs.length-2)+1≤k := by
 obtain ⟨⟨a,_⟩,rich⟩ := palette w q
 obtain ⟨b,ba,_⟩ := rich a a
 obtain ⟨c,ca,cb⟩ := rich a b
 obtain ⟨t,h0,h1,h2,h3,h4,e⟩ := labels hn a b c (Ne.symm ba) ca cb
 have size (i : Fin n) : 1≤card w (path n t i) ∧ card w (path n t i)≤2 := by
   constructor
   · apply (pos w _).mpr
     by_cases g : 0<i.val
     · exact ⟨_,.inl ⟨g,rfl⟩⟩
     exact ⟨_,.inr ⟨by omega,rfl⟩⟩
   rw [←two w (e i.val i.isLt)]
   exact mono (fun _ a => a.imp And.right And.right)
 obtain ⟨B,d,l,S,h,m⟩ := test w z q orig ex _ size (fails hn t)
 have r := repair hn t e (h1.trans h4.symm) (h3.trans h0.symm) B d l
 have le (i : Fin n) : w.xs.length-2≤load z loc S i := by
   have g : card w (B i)≤card w (pair (t i.val) (t (i.val+1))) := mono (r i)
   rw [two w (e _ i.isLt)] at g
   have := m i;omega
 obtain ⟨i,y,p,o⟩ := swapEnds hn t e (h1.trans h4.symm) (by rw [h2,h4];exact ca) B d
 have b : card w (B i)<card w (pair (t i.val) (t (i.val+1))) :=
   strict (w.all y) (r i) o p
 rw [two w (e _ i.isLt)] at b
 have := m i
 have g : 0<card u (fun j => w.xs.length-2<load z loc S j) := (pos u _).mpr ⟨i,by omega⟩
 have t := massFloor _ _ le u.xs
 rw [len,←tally] at t
 unfold card at g;omega
end Ring
