import Exchange
namespace Completion
open Classical Expansion Splice Exchange Selection Switch Critical Repair Locality Girth
variable {V : Type} {vs : List V} {side : V → Bool} {d k : Nat}
theorem unionBound {W : Type} (F : List V) (L : List W) (P : W → V → Prop)
 (Q : V → Prop) (h : ∀ x, Q x → ∃ w ∈ L, P w x)
 (m : Nat) (cap : ∀ w ∈ L, count F (P w) ≤ m) :
 count F Q ≤ L.length*m := by
 induction L generalizing Q with
 | nil =>
   rw [Tally.zero F (P:=Q) (fun x _ a => by simpa using h x a)]
   exact Nat.zero_le _
 | cons w L ih =>
   let R := fun x => Q x ∧ ¬ P w x
   have b := ih R (by
     rintro x ⟨q,n⟩
     obtain ⟨u,e,p⟩ := h x q
     rcases List.mem_cons.mp e with rfl|e
     · exact (n p).elim
     exact ⟨u,e,p⟩) (fun u e => cap u (by simp [e]))
   have a := cap w (by simp)
   have c : count F Q ≤ count F (P w) + count F R := by
     unfold count;rw [← addTotal];apply Expansion.compare;intro x
     by_cases p : P w x <;> by_cases q : Q x <;> simp [mark,R,p,q]
   rw [List.length_cons,Nat.succ_mul];omega

theorem maximum (L : List V) (f : V → Nat) (z : V) :
 ∃ x, ∀ y ∈ L, f y ≤ f x := by
 induction L with
 | nil => exact ⟨z,by simp⟩
 | cons a L ih =>
   obtain ⟨x,h⟩ := ih
   by_cases b : f a ≤ f x
   · exact ⟨x,fun y e => (List.mem_cons.mp e).elim (fun r => r.symm ▸ b) (h y)⟩
   refine ⟨a,fun y e => ?_⟩
   rcases List.mem_cons.mp e with rfl|e
   · exact Nat.le_refl _
   have := h y e;omega

def Event (vs : List V) (s j : Nat) (A : V → Prop) (G : V → V → Prop) :=
 count vs A = s ∧ Level vs A j G

theorem cover (fin : ∀ i, i ∈ vs) (F : List (V → V → Prop)) (s : Nat) :
 ∃ A, count F (Bad vs s) ≤ Tail.choose vs.length s * count F (Event vs s (s+s/10) A) := by
 obtain ⟨L,l,p⟩ := Forest.subsets vs s
 obtain ⟨A,h⟩ := maximum L (fun B => count F (Event vs s (s+s/10) B)) (fun _ => False)
 refine ⟨A,?_⟩
 rw [← l]
 apply unionBound F L _ _ _ _ h
 rintro G ⟨U,a,b⟩
 obtain ⟨B,e,z⟩ := p U a
 have eq : U = B := by funext i;exact propext (z i (fin i))
 subst B
 exact ⟨U,e,a,by unfold Level;omega⟩

theorem sparse (nd : vs.Nodup) (fin : ∀ j, j ∈ vs)
 (bal : ∀ t, 2*count vs (fun j => side j = t) = vs.length)
 (hd : 3 ≤ d) (big : 16*(d+1)^10 ≤ vs.length)
 (tiny : 12*d*(72*d)^20*k ≤ vs.length) :
 ∃ E, Regular vs side d 10 E ∧ Sparse vs E k := by
 have hp : 0 < (d+1)^10 := Nat.pow_pos (by omega)
 obtain ⟨F,nf,m,all⟩ := Forest.family nd fin (side:=side)
   (fun t => by have a := bal t;have b := bal (!t);omega)
   (by omega : 2*(d+1)^10 < vs.length)
 let U := fun s => Classical.choose (cover fin F s)
 let B := fun s i => if i = 0 then F.length else count F (Event vs s i (U s))
 have tiny' : 16*k ≤ vs.length := Nat.le_trans (Nat.mul_le_mul_right k
   (Nat.le_trans (by omega : 16 ≤ 12*d) (Nat.le_mul_of_pos_right _
     (Nat.pow_pos (by omega : 0 < 72*d))))) tiny
 have reg := fun E e => (all E).mp e
 suffices ∃ E ∈ F, Regular vs side d 10 E ∧ Sparse vs E k by
   obtain ⟨E,_,a,b⟩ := this;exact ⟨E,a,b⟩
 apply Selection.extract vs F side d k B reg (by omega) (by omega) m tiny
 · exact fun s a _ b => Forest.small nd fin reg s a b
 · intro s _ _;simp [B]
 · intro s _ sk i _
   by_cases a : count vs (U s) = s
   · have r := recurrence nd fin bal (by omega : 0 < d) big nf all
       (by omega : 16*count vs (U s) ≤ vs.length) i
     have eq (j) : Event vs s j (U s) = Level vs (U s) j := by
       funext G;simp [Event,a]
     rw [a] at r
     simp only [B, Nat.succ_ne_zero, if_false,eq]
     split
     · exact Nat.le_trans r (Nat.mul_le_mul_left _ (countBound _ _))
     exact r
   have z : count F (Event vs s (i+1) (U s)) = 0 :=
     Tally.zero _ (fun _ _ e => a e.1)
   simp [B,z]
 · intro s hs _
   simpa [B,U,show s+s/10 ≠ 0 by omega] using Classical.choose_spec (cover fin F s)

def denominator (d : Nat) := 12*d*(72*d)^20

def Witness (q d n : Nat) :=
 ∃ (V : Type) (vs : List V) (side : V → Bool) (G : V → V → Prop),
 vs.Nodup ∧ (∀ i, i ∈ vs) ∧ vs.length = n ∧ Regular vs side d 10 G ∧
 Conn G (fun _ => True) ∧ (∃ f : V → Fin q, Proper G f) ∧
 Sparse vs G (n / denominator d) ∧
 (∀ A, count vs A ≤ n / denominator d →
   ∃ c : V → Fin q, Exterior G A c ∧ ∀ f, Proper G f →
     count vs A ≤ (12 * volumeBound d 7) * count vs (Changed A c f)) ∧
 (∀ T, Cubic.Safe G q T → n / denominator d < T.length)

open Examples
theorem everyEven {q n : Nat} (hq : 3 ≤ q) (hd : q < d)
 (even : n % 2 = 0) (large : 16*(d+1)^10 ≤ n) : Witness q d n := by
 let m := n/2
 have size : n = 2*m := by dsimp [m];omega
 let l := List.range m
 let U := l.attach
 let vs := twins U
 let side := fun i : {x // x ∈ l} × Bool => i.2
 have nd : vs.Nodup := twinsND (attachND (List.nodup_range m))
 have fin (i) : i ∈ vs := (twinsMem U i).mpr (List.mem_attach l _)
 have len : vs.length = n := by
   dsimp only [vs,U,l];rw [twinsSize,List.length_attach,List.length_range,← size]
 have hp : 0 < (d+1)^10 := Nat.pow_pos (by omega)
 have z : 0 ∈ l := List.mem_range.mpr (by omega)
 have bal (t) : 2*count vs (fun i => side i = t) = vs.length := by
   exact (congrArg (2*·) (twinsCount U t)).trans (twinsSize U).symm
 let t := n / denominator d
 have small : 12*d*(72*d)^20*t ≤ vs.length := by
   rw [len];exact Nat.mul_div_le n (denominator d)
 obtain ⟨E,h,sp⟩ := sparse nd fin bal (by omega : 3 ≤ d) (by omega) small
 obtain ⟨G,g,s,c⟩ := Splice.connect nd fin (⟨0,z⟩,false) (by omega) (by decide : 3 ≤ 10) h sp
 have bp : ∀ i j, G i j → (side i = true ↔ ¬ side j = true) := by
   intro i j e
   have b := g.1.bip i j e
   cases a : side i <;> cases b' : side j <;> simp [a,b'] at b ⊢
 refine ⟨_,vs,side,G,nd,fin,len,g,c,⟨_,bgProper (by omega : 2 ≤ q) bp⟩,s,
   Repair.uniform vs nd fin g.1.sym bp ?_ hq hd g.2 t ?_⟩
 · apply Switch.high g.1.sym
   intro i j e r p
   exact Nat.le_trans (by decide : 8 ≤ 10) (g.1.long i j e p)
 intro A ha
 by_cases a : 0 < count vs A
 · have := s A ha a;omega
 have f := splitEdges vs G g.2 A
 rw [show count vs A = 0 by omega,Nat.mul_zero] at f
 omega
end Completion
#print axioms Completion.everyEven

namespace Completion
open Expansion Girth
theorem linear {q d N : Nat} (hq : 3 ≤ q) (hd : q < d)
 (room : 16*(d+1)^10 + 1 ≤ N) :
 (∃ n, n ≤ N ∧ N ≤ n+1 ∧ Witness q d n ∧
   ∀ L : Nat, n / denominator d < L → N ≤ denominator d * L) ∧
 (∀ {V : Type} (vs : List V), (∀ i, i ∈ vs) → vs.length ≤ N →
   ∀ E : V → V → Prop, (∃ c : V → Fin q, Proper E c) →
   ∀ _ : V, ∃ T, Cubic.Safe E q T ∧ T.length ≤ N) := by
 constructor
 · let n := 2*(N/2)
   have a : n ≤ N := by dsimp [n];omega
   have b : N ≤ n+1 := by dsimp [n];omega
   refine ⟨n,a,b,everyEven hq hd (by dsimp [n];omega) (by omega),?_⟩
   intro L h
   have p : 0 < denominator d := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
   have t := (Nat.div_lt_iff_lt_mul p).mp h
   rw [Nat.mul_comm] at t
   omega
 intro V vs fin cap E col x
 obtain ⟨c,h⟩ := col
 exact ⟨vs,⟨⟨x,fin x⟩,fun _ _ => ⟨c,h,fun y z => (z (fin y)).elim⟩⟩,cap⟩
end Completion
#print axioms Completion.linear
