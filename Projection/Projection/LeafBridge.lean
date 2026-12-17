import TransferResult
import FourTree
namespace Census
open Width Transfer Classical
variable {V : Type} {E : V → V → Prop} {D : V → Prop} {x y : V} {K : Nat}
def addLeaf (D : V → Prop) (x : V) := fun v => D v ∨ v=x
structure Tip (E : V → V → Prop) (D : V → Prop) (x y : V) : Prop where
 core : Conn E D
 fresh : ¬D x
 root : D y
 edge : E x y
theorem peel (u : Universe V) (T : Tree E) (c : Conn E D) (ne : ∃ v,D v) :
 (∃ x,D=(fun v => v=x)) ∨ ∃ A x y, Tip E A x y ∧ D=addLeaf A x := by
 apply build u T c ne
 · exact fun a _ => .inl ⟨a,rfl⟩
 · exact fun A _ k _ a b _ n d e => .inr ⟨A,a,b,⟨k,n,d,e⟩,rfl⟩
theorem splitWalk (T : Tree E) (p : Tip E D x y) {B : V → Prop}
 (s : ∀ v,B v → addLeaf D x v) {a b : V} (da : D a) (w : Walk E B a b) :
 (D b ∧ Walk E (fun v => B v ∧ D v) a b) ∨
 (b=x ∧ Walk E (fun v => B v ∧ D v) a y) := by
 induction w with
 | refl h => exact .inl ⟨da,.refl ⟨h,da⟩⟩
 | @edge i j _ e h ih =>
   rcases ih with ⟨di,r⟩|⟨rfl,r⟩
   · rcases s j h with dj|rfl
     · exact .inl ⟨dj,.edge r e ⟨h,dj⟩⟩
     have z := edgeOnly T p.core _ i y p.fresh di p.root (T.sym _ _ e) p.edge
     exact .inr ⟨rfl,z ▸ r⟩
   rcases s j h with dj|rfl
   · have z := edgeOnly T p.core i j y p.fresh dj p.root e p.edge
     exact .inl ⟨dj,z.symm ▸ r⟩
   exact False.elim (T.loop _ e)
def RootBudget (u : Universe V) (E : V → V → Prop) (D : V → Prop) (y : V) (K : Nat) :=
 ∀ A, Bounded u E 4 A → (∀ v,A v → D v) → A y → deg u.xs E A y≤2 → 1+card u A≤K
theorem leafBudget (u : Universe V) (T : Tree E) (p : Tip E D x y) :
 Feasible u E 4 K (addLeaf D x) ↔
 Feasible u E 4 K D ∧ deg u.xs E D y≤3 ∧ RootBudget u E D y K := by
 have ext (A : V → Prop) (s : ∀ v,A v → D v) (ay : A y) :
     deg u.xs E (addLeaf A x) x=1 := by
   apply unique u y ⟨p.edge,.inl ay⟩
   rintro v ⟨e,h|rfl⟩
   · exact edgeOnly T p.core _ _ _ p.fresh (s v h) p.root e p.edge
   exact False.elim (T.loop _ e)
 have up (A : V → Prop) (s : ∀ v,A v → D v) (ay : A y) (m : Nat) (l : 1≤m)
     (d : ∀ v,A v → deg u.xs E A v≤m) (g : deg u.xs E A y<m) :
     ∀ v,addLeaf A x v → deg u.xs E (addLeaf A x) v≤m := by
   rintro v (h|rfl)
   · by_cases e : E v x
     · have z := edgeOnly T p.core _ _ _ p.fresh (s v h) p.root (T.sym _ _ e) p.edge
       subst v
       unfold addLeaf;rw [delta u (fun a => p.fresh (s x a)) e];exact g
     apply Nat.le_trans _ (d v h)
     apply mono
     rintro i ⟨a,b|rfl⟩
     · exact ⟨a,b⟩
     exact False.elim (e a)
   rw [ext A s ay];exact l
 constructor
 · rintro ⟨_,_,d,b⟩
   have g := d y (.inl p.root)
   unfold addLeaf at g
   rw [delta u p.fresh (T.sym _ _ p.edge)] at g
   refine ⟨⟨p.core,⟨y,p.root⟩,?_,fun A a s => b A a (fun v h => .inl (s v h))⟩,by omega,?_⟩
   · exact fun v h => Nat.le_trans (mono (fun i a => ⟨a.1,.inl a.2⟩)) (d v (.inl h))
   intro A a s ay z
   have r := b (addLeaf A x) ⟨growConn T a.1 x y ay p.edge,⟨x,.inr rfl⟩,
     up A s ay 3 (by decide) a.2.2 (by omega)⟩ (fun v h => h.imp (s v) id)
   unfold addLeaf at r
   rw [plusPoint u A x (fun h => p.fresh (s x h))] at r
   omega
 · rintro ⟨f,g,b⟩
   refine ⟨growConn T p.core x y p.root p.edge,⟨x,.inr rfl⟩,
     up D (fun _ => id) p.root 4 (by decide) f.2.2.1 (by omega),?_⟩
   intro B a s
   by_cases h : B x
   · let A := fun v => B v ∧ D v
     have n : ¬A x := fun t => p.fresh t.2
     have eq : B=addLeaf A x := by
       funext v;apply propext
       exact ⟨fun t => (s v t).imp (fun j => ⟨t,j⟩) id,
         fun t => t.elim And.left (fun e => e.symm ▸ h)⟩
     by_cases ne : ∃ v,A v
     · obtain ⟨v,t⟩ := ne
       have r := (splitWalk T p s t.2 (a.1 v x t.1 h)).resolve_left (fun m => p.fresh m.1)
       have ay : A y := by cases r.2 with
                            | refl k => exact k
                            | edge _ _ k => exact k
       have c : Conn E A := by
         intro i j hi hj
         exact ((splitWalk T p s hi.2 (a.1 i j hi.1 hj.1)).resolve_right
           (fun m => p.fresh (m.1 ▸ hj.2))).2
       have d := a.2.2 y ay.1
       rw [eq] at d ⊢
       unfold addLeaf at d ⊢
       rw [delta u n (T.sym _ _ p.edge)] at d
       rw [plusPoint u A x n,Nat.add_comm]
       apply b A ⟨c,⟨y,ay⟩,?_⟩ (fun _ j => j.2) ay (by omega)
       exact fun i j => Nat.le_trans (mono (fun k m => ⟨m.1,m.2.1⟩)) (a.2.2 i j.1)
     have z := empty u (p:=A) (fun v m => ne ⟨v,m⟩)
     rw [eq];unfold addLeaf;rw [plusPoint u A x n,z]
     have o := f.2.2.2 (fun v => v=y) ⟨by rintro i j rfl rfl;exact .refl rfl,⟨y,rfl⟩,by
       rintro i rfl
       have e : deg u.xs E (fun v => v=i) i=0 := empty u (fun j t => T.loop i (t.2 ▸ t.1))
       omega⟩ (fun i e => e.symm ▸ p.root)
     rw [unique u (p:=fun v => v=y) y rfl (fun _ m => m)] at o
     exact o
   exact f.2.2.2 B a (fun i t => (s i t).resolve_right (fun e => h (e ▸ t)))

def Peeled (K n : Nat) :=
 ∃ (V : Type) (u : Universe V) (E : V → V → Prop) (D : V → Prop) (x y : V),
 Tree E ∧ Tip E D x y ∧ (fun _ => True)=addLeaf D x ∧
 Feasible u E 4 K D ∧ deg u.xs E D y≤3 ∧ RootBudget u E D y K ∧ 1+card u D=n

theorem peeledOrder {n : Nat} (h : 1<n) : Candidate 4 K n ↔ Peeled K n := by
 constructor
 · rintro ⟨V,u,E,T,f,rfl⟩
   have z : card u (fun _ => True)=u.xs.length := by simp [card,number]
   rcases peel u T f.1 f.2.1 with ⟨x,e⟩|⟨A,x,y,p,e⟩
   · rw [e,unique u (p:=fun v => v=x) x rfl (fun _ t => t)] at z
     omega
   rw [e] at f z
   obtain ⟨d,g,b⟩ := (leafBudget u T p).mp f
   refine ⟨V,u,E,A,x,y,T,p,e,d,g,b,?_⟩
   unfold addLeaf at z
   rw [plusPoint u A x p.fresh] at z
   omega
 rintro ⟨V,u,E,A,x,y,T,p,e,d,g,b,rfl⟩
 refine ⟨V,u,E,T,e.symm ▸ (leafBudget u T p).mpr ⟨d,g,b⟩,?_⟩
 have z : card u (fun _ => True)=u.xs.length := by simp [card,number]
 rw [e] at z
 unfold addLeaf at z
 rw [plusPoint u A x p.fresh] at z
 omega

open Extremal
def Encoded (K n : Nat) := ∃ t : Host 2, Whole K t ∧ 1+size t=n

theorem fourConditional {C : Type} (w : Universe C) (q : w.xs.length=4)
 (W : Nat) (l : 4≤W) (e : K=(W-2)/2)
 (bridge : ∀ n, 1<n → (Peeled K n ↔ Encoded K n)) :
 ∃ N k : Nat, Largest 4 K N ∧ Sharp w W (2*N+2) ∧
 3*2^k≤2*(K+2) ∧ 2*(K+2)<3*2^(k+1) ∧
 2*(N : Int)+2=Digits.total (2^k)+Digits.total (K+2-2^k) := by
 obtain ⟨N,g,s⟩ := arbitraryBudget w (by omega) W (by omega)
 rw [q,show 4-2=2 by decide,←e] at g;rw [q,show 4-2=2 by decide] at s
 obtain ⟨M,k,o,a,b,d⟩ := fourTree (K:=K) (by omega)
 have hn : 0<N := by
   obtain ⟨V,u,E,_,f,rfl⟩ := g.1
   have r := (pos u _).mpr f.2.1
   exact Nat.lt_of_lt_of_le r (List.length_filter_le _ _)
 obtain ⟨t,f,r⟩ := o.2
 have eq : N=M := by
   apply Nat.le_antisymm
   · by_cases h : 1<N
     · obtain ⟨u,j,rfl⟩ := (bridge N h).mp ((peeledOrder h).mp g.1)
       exact o.1 u j
     omega
   by_cases h : 1<M
   · exact g.2 M ((peeledOrder h).mpr ((bridge M h).mpr ⟨t,f,r⟩))
   omega
 rw [←eq] at d
 exact ⟨N,k,g,s,a,b,d⟩
end Census

namespace Census
open Width Transfer
theorem smallOrder {q K n : Nat} (l : K<q) (h : Candidate q K n) : n≤K := by
 obtain ⟨V,u,E,T,f,rfl⟩ := h
 have step (A : V → Prop) (c : Conn E A) (ne : ∃ v,A v) (a : card u A≤K+1) :
     card u A≤K := by
   apply f.2.2.2 A ⟨c,ne,?_⟩ (fun _ _ => trivial)
   intro v m
   have d : deg u.xs E A v < card u A :=
     strict (u.all v) (fun _ p => p.2) (fun p => T.loop v p.1) m
   omega
 have z : card u (fun _ => True)=u.xs.length := by simp [card,number]
 rw [←z]
 apply build u T f.1 f.2.1 (fun A => card u A≤K)
 · intro x _
   apply step (fun v => v=x) _ ⟨x,rfl⟩
   · rw [unique u (p:=fun i => i=x) x rfl (fun _ m => m)];omega
   rintro i j rfl rfl;exact .refl rfl
 intro A _ c a x y _ nx ay e
 apply step _ (growConn T c x y ay e) ⟨x,.inr rfl⟩
 rw [plusPoint u A x nx];omega

theorem firstBudgets {C : Type} (w : Universe C) (q : w.xs.length=4)
 (W : Nat) (l : 4≤W) (r : W≤5) :
 Largest 4 ((W-2)/2) 1 ∧ Sharp w W 4 ∧
 4=Digits.total 2+Digits.total (((W-2)/2)+2-2) := by
 obtain ⟨N,g,s⟩ := arbitraryBudget w (by omega) W (by omega)
 rw [q,show 4-2=2 by decide] at g s
 have b := smallOrder (by omega) g.1
 have a : 0<N := by
   obtain ⟨V,u,E,_,f,rfl⟩ := g.1
   exact Nat.lt_of_lt_of_le ((pos u _).mpr f.2.1) (List.length_filter_le _ _)
 have e : N=1 := by omega
 subst N
 refine ⟨g,s,?_⟩
 rw [show (W-2)/2=1 by omega]
 simp [Digits.total,Digits.ones]
end Census
namespace Census
open Width Transfer
theorem universeSize (n : Nat) : ∃ (V : Type) (u : Universe V), u.xs.length=n := by
 induction n with
 | zero => exact ⟨Empty,⟨[],by simp,fun x => nomatch x⟩,rfl⟩
 | succ n ih =>
   obtain ⟨V,u,rfl⟩ := ih
   refine ⟨Option V,⟨none :: u.xs.map some,?_,?_⟩,by simp⟩
   · simp only [List.nodup_cons]
     exact ⟨by simp,u.nd.map some (fun _ _ h e => h (Option.some.inj e))⟩
   rintro (_|x)
   · simp
   exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,u.all x,rfl⟩)

theorem smallExact {q K : Nat} (p : 1≤K) (l : K<q) : Largest q K K := by
 refine ⟨?_,fun _ => smallOrder l⟩
 obtain ⟨V,u,rfl⟩ := universeSize K
 have z : card u (fun _ => True)=u.xs.length := by simp [card,number]
 obtain ⟨o,_⟩ := (pos u (fun _ => True)).mp (by omega)
 let E := fun a b : V => a≠b ∧ (a=o ∨ b=o)
 have t : Tree E := by
   refine ⟨fun _ _ e => ⟨Ne.symm e.1,e.2.symm⟩,fun _ e => e.1 rfl,?_,?_⟩
   · intro r a b h g w
     by_cases e : r=o
     · subst r
       clear g
       induction w with
       | start => rfl
       | step _ d n ih => exact False.elim (h.1 (ih.trans (d.2.resolve_right n)).symm)
     exact (h.2.resolve_left e).trans (g.2.resolve_left e).symm
   rintro S ⟨a,h⟩ ⟨b,g⟩
   by_cases e : S o
   · exact ⟨o,b,e,g,fun k => g (k ▸ e),.inl rfl⟩
   exact ⟨a,o,h,e,fun k => e (k ▸ h),.inr rfl⟩
 refine ⟨V,u,E,t,⟨connected t,⟨o,trivial⟩,?_,?_⟩,rfl⟩
 · exact fun _ _ => Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_lt l)
 exact fun _ _ _ => List.length_filter_le _ _

theorem smallFour {C : Type} (w : Universe C) (q : w.xs.length=4)
 (W : Nat) (l : 4≤W) (r : W≤9) :
 let K := (W-2)/2
 Largest 4 K K ∧ Sharp w W (2*K+2) ∧
 2*(K : Int)+2=Digits.total 2+Digits.total (K+2-2) := by
 intro K
 have h : 1≤K ∧ K<4 := by dsimp only [K];omega
 have m := smallExact h.1 h.2
 obtain ⟨N,g,s⟩ := arbitraryBudget w (by omega) W (by omega)
 rw [q,show 4-2=2 by decide] at g s
 have e := Nat.le_antisymm (m.2 N g.1) (g.2 K m.1)
 subst N
 refine ⟨m,s,?_⟩
 have d : K=1 ∨ K=2 ∨ K=3 := by omega
 rcases d with a|a|a <;> rw [a] <;> simp [Digits.total,Digits.ones]
end Census
