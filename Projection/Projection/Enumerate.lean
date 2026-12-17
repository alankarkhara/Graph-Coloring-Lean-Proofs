import LeafBridge
namespace EnumTree
open Classical Census Width Minimal Transfer
variable {X Y : Type} {n m : Nat}
def Amount (p : X → Prop) (n : Nat) :=
 ∃ l : List X,l.Nodup ∧ (∀ x,x∈l ↔ p x) ∧ l.length=n
theorem unit (p : X → Prop) (a : X) (h : p a) (e : ∀ b,p b → b=a) : Amount p 1 :=
 ⟨[a],by simp,fun x => by simp;exact ⟨fun k => k.symm ▸ h,e x⟩,rfl⟩
theorem noneOf (p : X → Prop) (h : ∀ x,¬p x) : Amount p 0 :=
 ⟨[],by simp,fun x => by simp [h x],rfl⟩
theorem filtered (u : Universe X) (p : X → Prop) : Amount p (card u p) :=
 ⟨u.xs.filter (fun v => decide (p v)),List.Nodup.sublist (List.filter_sublist _) u.nd,
  fun x => by simp [u.all x],rfl⟩
theorem mapCount {p : X → Prop} {q : Y → Prop} (a : Amount p n) (f : X → Y)
 (s : ∀ x,p x → q (f x)) (j : ∀ x y,p x → p y → f x=f y → x=y)
 (r : ∀ y,q y → ∃ x,p x ∧ f x=y) : Amount q n := by
 obtain ⟨l,d,h,rfl⟩ := a
 refine ⟨l.map f,?_,?_,List.length_map _ _⟩
 · apply List.Pairwise.map
   · exact fun _ _ k => k
   exact List.Pairwise.imp_of_mem (fun {x y} a b k e => k (j x y ((h x).mp a) ((h y).mp b) e)) d
 intro y;rw [List.mem_map];simp only [h]
 constructor
 · rintro ⟨x,t,rfl⟩;exact s x t
 exact r y
def sum (f : X → Nat) : List X → Nat
 | [] => 0
 | x::xs => f x+sum f xs
theorem blocks (l : List X) (d : l.Nodup) (R : X → Y → Prop) (f : X → Nat)
 (a : ∀ x,x∈l → Amount (R x) (f x))
 (j : ∀ x y,x∈l → y∈l → ∀ z,R x z → R y z → x=y) :
 Amount (fun z => ∃ x,x∈l ∧ R x z) (sum f l) := by
 induction l with
 | nil => exact noneOf _ (by simp)
 | cons x l ih =>
   obtain ⟨n,d⟩ := List.nodup_cons.mp d
   obtain ⟨u,b,c,e⟩ := a x (by simp)
   have h := fun i (k : i∈l) => List.mem_cons_of_mem x k
   obtain ⟨v,g,t,w⟩ := ih d (fun i k => a i (h i k)) (fun i j' p q => j i j' (h i p) (h j' q))
   refine ⟨u++v,List.pairwise_append.mpr ⟨b,g,?_⟩,?_,by rw [List.length_append,e,w,sum]⟩
   · rintro i p k q rfl
     obtain ⟨y,m,o⟩ := (t i).mp q
     exact n ((j x y (by simp) (h y m) i ((c i).mp p) o).symm ▸ m)
   intro z;rw [List.mem_append,c,t]
   constructor
   · rintro (k|⟨y,m,o⟩)
     · exact ⟨x,by simp,k⟩
     exact ⟨y,h _ m,o⟩
   rintro ⟨y,m,o⟩
   rcases List.mem_cons.mp m with rfl|k
   · exact .inl o
   exact .inr ⟨y,k,o⟩
theorem fibres {p : X → Prop} {q : Y → Prop} (b : Amount p n) (R : X → Y → Prop)
 (a : ∀ x,p x → Amount (R x) m)
 (j : ∀ x y,p x → p y → ∀ z,R x z → R y z → x=y)
 (e : ∀ z,q z ↔ ∃ x,p x ∧ R x z) : Amount q (n*m) := by
 obtain ⟨l,d,h,rfl⟩ := b
 have g := blocks l d R (fun _ => m) (fun x k => a x ((h x).mp k))
   (fun x y u v => j x y ((h x).mp u) ((h y).mp v))
 have z : sum (fun _ => m) l=l.length*m := by
   clear g h d
   induction l with
   | nil => simp [sum]
   | cons => simp_all only [sum,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
 have t : q=(fun y => ∃ x,x∈l ∧ R x y) := funext fun y => propext (by simp only [h];exact e y)
 rw [t,←z];exact g
def fall (a : Nat) : Nat → Nat
 | 0 => 1
 | n+1 => fall a n*(a-n)
theorem peelFall (a n : Nat) : fall a (n+1)=a*fall (a-1) n := by
 induction n with
 | zero => simp [fall]
 | succ n ih =>
   rw [fall,ih,fall,Nat.mul_assoc,show a-(n+1)=a-1-n by omega]
def prod (f : X → Nat) : List X → Nat
 | [] => 1
 | x::xs => f x*prod f xs
theorem mulProd (f g : X → Nat) (l : List X) :
 prod (fun x => f x*g x) l=prod f l*prod g l := by
 induction l with
 | nil => rfl
 | cons a l ih => rw [prod,prod,prod,ih];ac_rfl
theorem oneProd (l : List X) (f : X → Nat) (h : ∀ x,x∈l → f x=1) : prod f l=1 := by
 induction l with
 | nil => rfl
 | cons x l ih => rw [prod,h _ (by simp),ih (fun i m => h i (List.mem_cons_of_mem _ m)),Nat.one_mul]
theorem replaceProd (l : List X) (d : l.Nodup) (f g : X → Nat) (y : X) (k : Nat)
 (a : y∈l) (b : g y=f y*k) (e : ∀ x,x≠y → g x=f x) : prod g l=prod f l*k := by
 induction l with
 | nil => contradiction
 | cons x l ih =>
   obtain ⟨u,nd⟩ := List.nodup_cons.mp d
   rw [prod,prod]
   by_cases z : x=y
   · subst x
     have h : prod g l=prod f l := by
       clear ih d nd a
       induction l with
       | nil => rfl
       | cons v l ih =>
         simp only [List.mem_cons,not_or] at u
         rw [prod,prod,e v (Ne.symm u.1),ih u.2]
     rw [b,h];ac_rfl
   rw [e x z,ih nd ((List.mem_cons.mp a).resolve_left (Ne.symm z)),Nat.mul_assoc]
variable {V C P : Type} {E : V → V → Prop} {F D : V → Prop}
theorem grow (u : Universe V) (T : Tree E) (c : Conn E F) (k : Conn E D)
 (ne : ∃ v,D v) (s : ∀ v,D v → F v)
 (R : (V → Prop) → Prop) (start : R D)
 (step : ∀ A,(∀ v,D v → A v) → (∀ v,A v → F v) → Conn E A → R A →
   ∀ x y,F x → ¬A x → A y → E x y → R (addLeaf A x)) : R F := by
 let H := fun n => ∃ A,(∀ v,D v → A v) ∧ (∀ v,A v → F v) ∧ Conn E A ∧ R A ∧ card u A=n
 have bd (A : V → Prop) : card u A≤u.xs.length := List.length_filter_le _ _
 obtain ⟨_,⟨A,ds,sub,co,r,rfl⟩,top⟩ := Extremal.boundedMax H u.xs.length
   ⟨_,bd _,D,fun _ => id,s,k,start,rfl⟩
 by_cases more : ∃ v,F v ∧ ¬A v
 · obtain ⟨v,h⟩ := ne
   obtain ⟨x,y,fx,nx,dy,e⟩ := exitEdge c sub ⟨v,ds v h⟩ more
   have ed := T.sym _ _ e
   have t := top _ (bd (addLeaf A x)) ⟨_,fun i a => .inl (ds i a),
     fun i h => h.elim (sub i) (fun z => z.symm ▸ fx),growConn T co _ _ dy ed,
     step A ds sub co r x y fx nx dy ed,rfl⟩
   unfold addLeaf at t;rw [plusPoint u A x nx] at t;omega
 have eq : A=F := funext fun v => propext ⟨sub v,fun f => byContradiction fun g => more ⟨v,f,g⟩⟩
 exact eq ▸ r
theorem hull (u : Universe V) (T : Tree E) (co : Conn E D) (ne : ∃ v,D v)
 (g : ∀ v,F v → ¬D v → 2≤deg u.xs E F v) : ∀ v,F v → D v := by
 have z : ∀ v,F v → True := fun _ _ => trivial
 revert z
 change (∀ v,F v → (fun _ => True) v) → _
 apply grow u T (connected T) co ne (fun _ _ => trivial) (fun A => (∀ v,F v → A v) → ∀ v,F v → D v) id
 intro A s _ c ih x y _ n a e h
 apply ih
 intro v m
 rcases h v m with k|rfl
 · exact k
 have b := g v m (fun d => n (s v d))
 have t : deg u.xs E F v≤card u (fun i => i=y) := by
   apply mono
   rintro i ⟨l,j⟩
   rcases h i j with q|rfl
   · exact edgeOnly T c _ _ _ n q a l e
   exact False.elim (T.loop _ l)
 rw [unique u (p:=fun i => i=y) y rfl (fun _ k => k)] at t
 omega
