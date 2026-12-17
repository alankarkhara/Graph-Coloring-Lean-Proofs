import Pieces
import Expansion
namespace Breadth
open Classical Critical Pieces Expansion
variable {V : Type} {E H : V → V → Prop} {P : V → Prop}
 {o x y z : V} {r n m : Nat} {L : List V}

structure Tree (E : V → V → Prop) (o : V) (r : Nat) where
 depth : V → Nat
 parent : V → V
 exactLevel : ∀ i, ball E o r i → ∀ j, ball E o j i ↔ depth i ≤ j
 root : parent o = o
 step : ∀ i, ball E o r i → i ≠ o →
   ball E o r (parent i) ∧ E (parent i) i ∧ depth (parent i) + 1 = depth i

theorem bigger (a : ball E o n x) (l : n ≤ m) : ball E o m x := by
 induction l with
 | refl => exact a
 | step _ ih => exact Or.inl ih

theorem least (a : ball E o r x) : ∃ d, ∀ j, ball E o j x ↔ d ≤ j := by
 induction r with
 | zero => exact ⟨0,fun _ => ⟨fun _ => Nat.zero_le _,bigger a⟩⟩
 | succ r ih =>
   by_cases h : ball E o r x
   · exact ih h
   exact ⟨r+1,fun j => ⟨fun b => byContradiction fun l => h (bigger b (by omega)),bigger a⟩⟩

theorem build (E : V → V → Prop) (o : V) (r : Nat) : Nonempty (Tree E o r) := by
 let d := fun i => if a : ball E o r i then choose (least a) else 0
 have spec (i) (a : ball E o r i) (j) : ball E o j i ↔ d i ≤ j := by
   simp only [d,dif_pos a];exact choose_spec (least a) j
 have prev (i) (a : ball E o r i ∧ i ≠ o) :
     ∃ u, ball E o r u ∧ E u i ∧ d u + 1 = d i := by
   have s := spec i a.1
   have lim := (s r).mp a.1
   have b := (s (d i)).mpr (Nat.le_refl _)
   generalize eq : d i = t at b
   cases t with
   | zero => exact False.elim (a.2 (by simpa [ball] using b))
   | succ t =>
     rw [ball] at b
     rcases b with h|⟨u,hu,e⟩
     · have := (s t).mp h;omega
     have m := bigger hu (show t ≤ r by omega)
     have v := spec u m
     have f := (v t).mp hu
     have g := (s (d u+1)).mp (Or.inr ⟨u,(v (d u)).mpr (Nat.le_refl _),e⟩)
     exact ⟨u,m,e,by omega⟩
 let p := fun i => if a : ball E o r i ∧ i ≠ o then choose (prev i a) else o
 refine ⟨⟨d,p,spec,by simp [p],?_⟩⟩
 intro i b ne
 have a := And.intro b ne
 simp only [p,dif_pos a]
 exact choose_spec (prev i a)

def Tree.edge (t : Tree E o r) (i j : V) :=
 (ball E o r i ∧ i ≠ o ∧ t.parent i = j) ∨ (ball E o r j ∧ j ≠ o ∧ t.parent j = i)

theorem Tree.sym (t : Tree E o r) (i j) (a : t.edge i j) : t.edge j i := a.symm

theorem Tree.sub (t : Tree E o r) (sym : ∀ i j, E i j → E j i)
 (i j) (e : t.edge i j) : E i j := by
 rcases e with ⟨m,a,rfl⟩|⟨m,a,rfl⟩
 · exact sym _ _ (t.step _ m a).2.1
 exact (t.step _ m a).2.1

inductive Trip (H : V → V → Prop) (P : V → Prop) (x : V) : V → Nat → Prop where
 | start : P x → Trip H P x x 0
 | next {y z n} : Trip H P x y n → H y z → P z → Trip H P x z (n+1)

theorem climb (t : Tree E o r) (a : ball E o r x) :
 Trip t.edge (ball E o r) o x (t.depth x) := by
 have run (d) (i) (b : ball E o r i) (eq : t.depth i = d) : Trip t.edge (ball E o r) o i d := by
   induction d generalizing i with
   | zero =>
     have h := (t.exactLevel i b 0).mpr (by omega)
     have e : i = o := by simpa [ball] using h
     subst i;exact .start b
   | succ n ih =>
     have ne : i ≠ o := by
       intro k;subst i
       have := (t.exactLevel o b 0).mp (by simp [ball]);omega
     obtain ⟨m,_,e⟩ := t.step i b ne
     exact .next (ih _ m (by omega)) (.inr ⟨b,ne,rfl⟩) b
 exact run _ _ a rfl

theorem concat (a : Trip H P x y n) (b : Trip H P y z m) : Trip H P x z (n+m) := by
 induction b with
 | start => exact a
 | next _ e h ih => exact .next ih e h

theorem back (sym : ∀ i j, H i j → H j i) (a : Trip H P x y n) : Trip H P y x n := by
 induction a with
 | start h => exact .start h
 | @next i j n path e m ih =>
   have hi : P i := by cases path <;> assumption
   rw [Nat.add_comm n 1]
   exact concat (.next (.start m) (sym _ _ e) hi) ih

inductive Chain (H : V → V → Prop) (x : V) : V → List V → Prop where
 | single : Chain H x x [x]
 | next {y z L} : Chain H x y L → H y z → z ∉ L → Chain H x z (z::L)

theorem Chain.ends (a : Chain H x y L) : x ∈ L ∧ y ∈ L := by
 induction a with
 | single => simp
 | next _ _ _ ih => exact ⟨List.mem_cons_of_mem _ ih.1,List.mem_cons_self ..⟩

theorem truncate (a : Chain H x y L) (m : z ∈ L) :
 ∃ M, Chain H x z M ∧ M ⊆ L ∧ M.length ≤ L.length := by
 induction a with
 | single =>
   simp at m;subst z;exact ⟨_,.single,fun _ b => b,Nat.le_refl _⟩
 | @next i j K p e ne ih =>
   rcases List.mem_cons.mp m with eq|b
   · subst z;exact ⟨_,.next p e ne,fun _ l => l,Nat.le_refl _⟩
   obtain ⟨M,h,s,n⟩ := ih b
   exact ⟨M,h,fun _ l => List.mem_cons_of_mem _ (s l),by simp;omega⟩

theorem simplifyTrip (w : Trip H P x y n) :
 ∃ M, Chain H x y M ∧ (∀ i, i ∈ M → P i) ∧ M.length ≤ n+1 := by
 induction w with
 | start h => exact ⟨_,.single,by simpa,by simp⟩
 | @next i j n _ e m ih =>
   obtain ⟨M,p,s,b⟩ := ih
   by_cases a : j ∈ M
   · obtain ⟨N,t,u,f⟩ := truncate p a
     exact ⟨N,t,fun v l => s v (u l),by omega⟩
   refine ⟨_,.next p e a,?_,by simp;omega⟩
   intro v l
   rcases List.mem_cons.mp l with rfl|h
   · exact m
   exact s v h

theorem follow (a : Chain H x y L) (sub : ∀ i j, H i j → E i j)
 (sym : ∀ i j, E i j → E j i) : Conn E (region L) := by
 have go (i) (m : i ∈ L) : Walk E (region L) x i := by
   obtain ⟨M,p,b,len⟩ := truncate a m
   clear m len
   induction p with
   | single => exact .refl (b (by simp))
   | next _ e _ ih => exact .edge (ih (fun _ h => b (List.mem_cons_of_mem _ h))) (sub _ _ e) (b (List.mem_cons_self ..))
 exact fun i j a b => Critical.append (reverseWalk sym (go i a)) (go j b)

def withoutV (L : List V) (z : V) := fun v => v ∈ L ∧ v ≠ z

theorem sides (a : Chain H x y L) (sub : ∀ i j, H i j → E i j)
 (sym : ∀ i j, E i j → E j i) (z i) (mi : withoutV L z i) :
 Walk E (withoutV L z) i x ∨ Walk E (withoutV L z) i y := by
 induction a with
 | single =>
   have e : i = x := List.mem_singleton.mp mi.1
   subst i;exact .inl (.refl mi)
 | @next u v M p e nv ih =>
   by_cases iv : i = v
   · subst i;exact .inr (.refl mi)
   have m := (List.mem_cons.mp mi.1).resolve_left iv
   have lift (j) (h : withoutV M z j) : withoutV (v::M) z j := ⟨List.mem_cons_of_mem _ h.1,h.2⟩
   by_cases vz : v = z
   · have f := follow p sub sym i x m p.ends.1
     left
     exact liftWalk (fun j b => lift j ⟨b,fun eq => nv ((eq.trans vz.symm) ▸ b)⟩) f
   rcases ih ⟨m,mi.2⟩ with l|r
   · exact .inl (liftWalk lift l)
   exact .inr (.edge (liftWalk lift r) (sub _ _ e) ⟨by simp,vz⟩)

theorem lastIn (w : Walk E P x y) : P y := by cases w <;> assumption

theorem cycleRobust (a : Chain H x y L) (sub : ∀ i j, H i j → E i j)
 (sym : ∀ i j, E i j → E j i) (e : E x y) : Robust E (region L) := by
 refine ⟨follow a sub sym,?_⟩
 intro v _ i j mi mj
 rcases sides a sub sym v i mi with p|p <;> rcases sides a sub sym v j mj with s|s
 · exact Critical.append p (reverseWalk sym s)
 · exact Critical.append (.edge p e (lastIn (P:=withoutV L v) s)) (reverseWalk sym s)
 · exact Critical.append (.edge p (sym _ _ e) (lastIn (P:=withoutV L v) s)) (reverseWalk sym s)
 exact Critical.append p (reverseWalk sym s)

theorem firstEdge (w : Walk E P x y) (ne : x ≠ y) : ∃ i, P i ∧ E x i := by
 induction w with
 | refl => exact False.elim (ne rfl)
 | @edge i j _ e m ih =>
   by_cases h : x = i
   · subst i;exact ⟨j,m,e⟩
   exact ih h

theorem degreeTwo (loop : ∀ v, ¬ E v v) (ro : Robust E P) (mx : P x) (my : P y) (mz : P z)
 (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : Two E P := by
 have other (v w : V) : ∃ i, P i ∧ i ≠ v ∧ i ≠ w := by
   by_cases a : x ≠ v ∧ x ≠ w
   · exact ⟨x,mx,a⟩
   by_cases b : y ≠ v ∧ y ≠ w
   · exact ⟨y,my,b⟩
   refine ⟨z,mz,?_⟩
   simp only [not_and,not_not] at a b
   constructor
   · intro eq;subst v
     exact xy ((a xz).trans (b yz).symm)
   intro eq;subst w
   exact xy ((byContradiction (fun nv => xz (a nv))).trans
     (byContradiction (fun nv => yz (b nv))).symm)
 intro i m
 obtain ⟨u,mu,ui,_⟩ := other i i
 obtain ⟨j,mj,ij⟩ := firstEdge (ro.1 i u m mu) (Ne.symm ui)
 by_cases ji : j = i
 · subst j
   exact False.elim (loop i ij)
 obtain ⟨v,mv,vi,vj⟩ := other i j
 obtain ⟨l,ml,il⟩ := firstEdge (ro.2 j mj i v ⟨m,Ne.symm ji⟩ ⟨mv,vj⟩) (Ne.symm vi)
 exact ⟨j,l,mj,ml.1,ij,il,Ne.symm ml.2⟩

theorem third (a : Chain H x y L) (ne : x ≠ y) (no : ¬ H x y) :
 ∃ v, v ∈ L ∧ x ≠ v ∧ y ≠ v := by
 cases a with
 | single => exact False.elim (ne rfl)
 | @next u v M p e nv =>
   exact ⟨u,List.mem_cons_of_mem _ p.ends.2,fun h => no (h.symm ▸ e),
     fun h => nv (h.symm ▸ p.ends.2)⟩

theorem seeds (t : Tree E o r) (sym : ∀ i j, E i j → E j i)
 (loop : ∀ i, ¬ E i i) (bound : r ≤ n) : Seeds E t.edge (ball E o r) n := by
 intro i j mi mj e no
 have w := concat (back t.sym (climb t mi)) (climb t mj)
 obtain ⟨M,p,s,l⟩ := simplifyTrip w
 have ne : i ≠ j := by intro eq;subst j;exact loop i e
 obtain ⟨v,mv,iv,jv⟩ := third p ne no
 have ro := cycleRobust p (t.sub sym) sym e
 have di := (t.exactLevel i mi r).mp mi
 have dj := (t.exactLevel j mj r).mp mj
 exact ⟨region M,⟨s,ro,degreeTwo loop ro p.ends.1 p.ends.2 mv ne iv jv,
   follow p (fun _ _ h => h) t.sym,⟨M,rfl,by omega⟩⟩,p.ends⟩

variable {A : V → Prop} {t : Tree E o r}

def Child (t : Tree E o r) (A : V → Prop) (i : V) :=
 A i ∧ i ≠ o ∧ A (t.parent i)

inductive Below (t : Tree E o r) (A : V → Prop) (v : V) : V → Prop where
 | root : Below t A v v
 | down {i} : Child t A i → Below t A v (t.parent i) → Below t A v i

theorem top (sub : ∀ i, A i → ball E o r i) (co : Conn t.edge A) (ne : ∃ i, A i) :
 ∃ v, A v ∧ ∀ i, Child t A i ↔ A i ∧ i ≠ v := by
 have find (d) (i) (a : A i) (h : t.depth i = d) : ∃ v, A v ∧ ¬ Child t A v := by
   induction d generalizing i with
   | zero =>
     exact ⟨i,a,fun m => by have := (t.step i (sub i a) m.2.1).2.2;omega⟩
   | succ n ih =>
     by_cases b : Child t A i
     · have := (t.step i (sub i a) b.2.1).2.2
       exact ih _ b.2.2 (by omega)
     exact ⟨i,a,b⟩
 obtain ⟨u,au⟩ := ne
 obtain ⟨v,av,nv⟩ := find _ u au rfl
 refine ⟨v,av,fun i => ⟨fun h => ⟨h.1,fun eq => nv (eq ▸ h)⟩,?_⟩⟩
 have go {j} (w : Walk t.edge A v j) : Below t A v j := by
   induction w with
   | refl => exact .root
   | @edge b j p e m ih =>
     have ab := lastIn p
     rcases e with ⟨_,bo,rfl⟩|⟨_,jo,rfl⟩
     · cases ih with
       | root => exact False.elim (nv ⟨ab,bo,m⟩)
       | down _ old => exact old
     exact .down ⟨m,jo,ab⟩ ih
 intro h
 have b := go (co v i av h.1)
 cases b with
 | root => exact False.elim (h.2 rfl)
 | down a _ => exact a
end Breadth
