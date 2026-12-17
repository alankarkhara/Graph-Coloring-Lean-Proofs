import Examples
namespace Regimes
open Classical Expansion Examples
variable {N q k : Nat}
theorem exponential (b n : Nat)  :
 (b+n)*b^n ≤ b*(b+1)^n := by
 induction n with
 | zero => simp
 | succ n ih =>
   have z : (b+n+1)*b ≤ (b+n)*(b+1) := by rw [Nat.succ_mul,Nat.mul_succ];omega
   rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc b ((b+1)^n)]
   apply Nat.le_trans _ (Nat.mul_le_mul_right (b+1) ih)
   rw [Nat.mul_comm (b^n),← Nat.mul_assoc,Nat.mul_assoc (b+n),Nat.mul_comm (b^n),← Nat.mul_assoc]
   exact Nat.mul_le_mul_right _ z

theorem doubling (b : Nat) (hb : 0 < b) : 2*b^b ≤ (b+1)^b := by
 apply Nat.le_of_mul_le_mul_left _ hb
 rw [← Nat.mul_assoc,show b*2 = b+b by omega]
 exact exponential b b

theorem base (q : Nat) : q+1 ≤ 2^q := by
 induction q with
 | zero => simp
 | succ n ih => rw [Nat.pow_succ];omega

theorem roomRadius (hq : 3 ≤ q) (cap : N < 2*((q+1)^(k+1)+1)) :
 Radius q N ((q*q)*(q*(k+2))) := by
 have a : N ≤ (q+1)^(k+2) := by
   rw [Nat.pow_succ]
   have h := Nat.mul_le_mul_left ((q+1)^(k+1)) (show 4 ≤ q+1 by omega)
   have p : 0 < (q+1)^(k+1) := Nat.pow_pos (by omega)
   omega
 have b := Nat.le_trans a (Nat.pow_le_pow_left (base q) (k+2))
 rw [← Nat.pow_mul] at b
 unfold Radius
 rw [Nat.pow_mul _ (q*q),Nat.pow_mul (q*q+1) (q*q)]
 apply Nat.le_trans (Nat.mul_le_mul_right _ b)
 rw [← Nat.mul_pow]
 exact Nat.pow_le_pow_left (doubling _ (Nat.mul_pos (by omega) (by omega))) _

theorem bracket (q N k : Nat) (hq : 3 ≤ q) (room : 2*((q+1)^k+1) ≤ N) :
 ∃ j, k ≤ j ∧ 2*((q+1)^j+1) ≤ N ∧ N < 2*((q+1)^(j+1)+1) := by
 by_cases h : 2*((q+1)^(k+1)+1) ≤ N
 · obtain ⟨j,b,c,d⟩ := bracket q N (k+1) hq h
   exact ⟨j,by omega,c,d⟩
 exact ⟨k,Nat.le_refl _,room,by omega⟩
termination_by N-k
decreasing_by
 have := Nat.le_trans (base (k+1)) (Nat.pow_le_pow_left (show 2 ≤ q+1 by omega) (k+1))
 omega

def Upper (q N b : Nat) :=
 ∀ {V : Type} (vs : List V), vs.Nodup → (∀ i, i ∈ vs) → vs.length ≤ N →
 ∀ E : V → V → Prop, Switch.Sym E → (∀ i, ¬ E i i) →
 (∀ i, count vs (E i) = q) → (∃ c : V → Fin q, Girth.Proper E c) →
 ∀ _ : V, ∃ S, Cubic.Safe E q S ∧ S.length ≤ b

theorem logarithmic (hq : 3 ≤ q) (room : 2*((q+1)^5+1) ≤ N) :
 ∃ k, 5 ≤ k ∧ 2*((q+1)^k+1) ≤ N ∧ N < 2*((q+1)^(k+1)+1) ∧
 GraphWitness q k N ∧ Upper q N ((16*(q*q)*q+2)*(k-3)) := by
 obtain ⟨j,a,b,c⟩ := bracket q N 5 hq room
 refine ⟨j,a,b,c,lower hq a b,?_⟩
 intro V vs nd fin le E s loop deg col o
 obtain ⟨L,safe,l⟩ := Tally.smallRegion vs nd fin E s loop deg o hq col
   (roomRadius hq (Nat.lt_of_le_of_lt le c))
 refine ⟨L,safe,?_⟩
 have h := Nat.mul_le_mul_left (4*(q*q)*q) (show j+2 ≤ 4*(j-3) by omega)
 rw [← Nat.mul_assoc (4*(q*q)*q) 4] at h
 have eq : 4*(q*q)*q*4 = 16*(q*q)*q := by
   rw [Nat.mul_comm _ 4,← Nat.mul_assoc,← Nat.mul_assoc]
 rw [eq,Nat.mul_assoc 4 (q*q),Nat.mul_assoc 4,Nat.mul_assoc (q*q)] at h
 rw [Nat.add_mul]
 omega

theorem singleton {V : Type} (vs : List V) (fin : ∀ i, i ∈ vs)
 (E : V → V → Prop) (s : Switch.Sym E) (loop : ∀ i, ¬ E i i) (x : V)
 (hq : 3 ≤ q) (deg : count vs (E x) < q) : Cubic.Safe E q [x] := by
 refine ⟨⟨x,by simp⟩,?_⟩
 intro c out
 have spare : ∃ a, ∀ i, E x i → c i ≠ a := by
   apply byContradiction;intro no
   have sur (a : Fin q) : ∃ i, E x i ∧ c i = a := by
     apply byContradiction;intro n
     exact no ⟨a,fun i e p => n ⟨i,e,p⟩⟩
   obtain ⟨idx,inj⟩ := Tally.index vs (E x) (by omega : 0 < q-1) (by omega)
   let f := fun a => choose (sur a)
   have spec (a) : E x (f a) ∧ c (f a) = a := choose_spec (sur a)
   let g := fun a => (⟨(idx (f a)).val,by have := (idx (f a)).isLt;omega⟩ : Fin q)
   have unique (a b) (h : g a = g b) : a = b := by
     have eq := inj _ _ (fin _) (fin _) (spec a).1 (spec b).1 (Fin.ext (congrArg (@Fin.val q) h))
     exact (spec a).2.symm.trans ((congrArg c eq).trans (spec b).2)
   obtain ⟨a,m⟩ := Audit.onto q g unique ⟨q-1,by omega⟩
   have e : (idx (f a)).val = q-1 := congrArg Fin.val m
   exact (Nat.ne_of_lt (idx (f a)).isLt) e
 obtain ⟨a,h⟩ := spare
 refine ⟨fun i => if i = x then a else c i,?_,fun i n => if_neg (by simpa using n)⟩
 intro i j e
 dsimp only
 split <;> split
 · subst i;subst j;exact False.elim (loop x e)
 · subst i;exact Ne.symm (h j e)
 · subst j;exact h i (s _ _ e)
 exact out i j (by simp;assumption) (by simp;assumption) e

def Admissible (q d N : Nat) :=
 ∃ (A : Type) (l : List A) (E : A → A → Prop) (side : A → Bool),
 l.Nodup ∧ (∀ i, i ∈ l) ∧ 0 < l.length ∧ l.length ≤ N ∧
 Switch.Sym E ∧ (∀ i, ¬ E i i) ∧ Switch.Bip side E ∧ Critical.Conn E (fun _ => True) ∧
 (∀ i, count l (E i) = d) ∧ ∃ c : A → Fin q, Girth.Proper E c

theorem below {d : Nat} (hq : 3 ≤ q) (lt : d < q) (big : 2*d+1 ≤ N) :
 Admissible q d N ∧
 ∀ {V : Type} (vs : List V), (∀ i, i ∈ vs) →
 ∀ E : V → V → Prop, Switch.Sym E → (∀ i, ¬ E i i) →
 (∀ i, count vs (E i) = d) → ∀ x, Cubic.Safe E q [x] := by
 refine ⟨?_,fun vs fin E s l deg x => singleton vs fin E s l x hq (by rw [deg];exact lt)⟩
 by_cases z : d = 0
 · subst d
   refine ⟨Unit,[()],fun _ _ => False,fun _ => false,by simp,by simp,by simp,by simp;omega,
     fun _ _ e => e.elim,fun _ e => e,fun _ _ e => e.elim,?_,?_,
     fun _ => ⟨0,by omega⟩,fun _ _ e => e.elim⟩
   · intro i j _ _;cases i;cases j;exact .refl trivial
   exact fun _ => Tally.zero _ (fun _ _ e => e)
 let l := List.range d
 let W := {i // i ∈ l}
 let A := W × Bool
 let E := fun i j : A => i.2 ≠ j.2
 have len : (twins l.attach).length = 2*d := by
   rw [twinsSize,List.length_attach,List.length_range]
 refine ⟨A,twins l.attach,E,Prod.snd,twinsND (attachND (List.nodup_range d)),
   fun i => (twinsMem l.attach i).mpr (List.mem_attach _ _),by omega,by omega,
   fun _ _ h => Ne.symm h,fun _ e => e rfl,fun _ _ h => h,?_,?_,?_⟩
 · intro i j _ _
   by_cases e : E i j
   · exact .edge (.refl trivial) e trivial
   let u : A := (i.1,!i.2)
   have h : i.2 = j.2 := byContradiction e
   have iu : E i u := by simp [E,u]
   have uj : E u j := by simp [E,u,h]
   exact .edge (.edge (.refl trivial) iu trivial) uj trivial
 · intro i
   have eq : E i = fun j => j.2 = (!i.2) := by
     funext j;apply propext;dsimp only [E];cases i.2 <;> cases j.2 <;> decide
   rw [eq,twinsCount,List.length_attach,List.length_range]
 refine ⟨fun i => if i.2 then ⟨1,by omega⟩ else ⟨0,by omega⟩,?_⟩
 intro i j e a
 have v := congrArg Fin.val a
 dsimp only [E] at e
 cases u : i.2 <;> cases w : j.2 <;> simp [u,w] at e v
end Regimes
