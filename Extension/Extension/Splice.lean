import Repair
namespace Splice
open Classical Critical Switch Tally Expansion
variable {V : Type} {E F : V → V → Prop} {vs : List V} {d k t : Nat}
 {side : V → Bool} {x y u v : V} {A D : V → Prop}

def swap (E : V → V → Prop) (x y u v : V) := Switched (Cut E x y) x y u v
def Regular (vs : List V) (side : V → Bool) (d k : Nat) (E : V → V → Prop) :=
 Good vs side d k E ∧ ∀ i, count vs (E i) = d

structure Move (E : V → V → Prop) (side : V → Bool) (k : Nat) (x y u v : V) : Prop where
 xy : E x y
 uv : E u v
 opposite : side x ≠ side u
 xu : Far E k x u
 yu : Far E k y u
 yv : Far E k y v

theorem changes (nd : vs.Nodup) (fin : ∀ i, i ∈ vs)
 (h : Regular vs side d k E) (hk : 3 ≤ k) (m : Move E side k x y u v) :
 Regular vs side d k (swap E x y u v) := by
 have s := h.1.sym
 have b := h.1.bip
 have xy := b x y m.xy
 have uv := b u v m.uv
 have yv : side y ≠ side v := by
   have a := m.opposite
   cases p : side x <;> cases r : side y <;> cases w : side u <;> cases z : side v <;>
     simp [p,r,w,z] at xy uv a ⊢
 have nx : x ≠ y := fun e => xy (congrArg side e)
 have nu : u ≠ v := fun e => uv (congrArg side e)
 have a := separated hk m.xu
 have c := separated hk m.yu
 have f := separated hk m.yv
 let G := Cut E x y
 have sub (i j) (e : G i j) := e.1
 have sg : Sym G := cutSym s
 have guv : G u v := by
   refine ⟨m.uv,?_⟩
   rintro (⟨e,_⟩|⟨e,_⟩)
   · exact a.1 e.symm
   exact c.1 e.symm
 have reg (i) : count vs (swap E x y u v i) = d := by
   have first : ¬ Cut G u v x u := fun e => a.2 e.1.1
   have second : ¬ Add (Cut G u v) x u y v := by
     rintro (e|⟨l,_⟩|⟨l,_⟩)
     · exact f.2 e.1.1
     · exact nx l.symm
     exact c.1 l
   have z := loss nd fin sg nu guv i
   have l : count vs (E i) = count vs (G i) + mark (fun j => j=x) i + mark (fun j => j=y) i :=
     loss nd fin s nx m.xy i
   change count vs (Add (Add (Cut G u v) x u) y v i) = d
   rw [gain nd fin (addSym (cutSym sg)) f.1 second,gain nd fin (cutSym sg) a.1 first]
   have := h.2 i
   omega
 have bip : Bip side (Cut G u v) := fun _ _ e => b _ _ e.1.1
 exact ⟨⟨addSym (addSym (cutSym sg)),addBip (addBip bip m.opposite) yv,
   fun i => Nat.le_of_eq (reg i),switching sg (cutLong h.1.long) guv
   (fun p => m.xu (Switch.lift sub p)) (fun p => m.yu (Switch.lift sub p))
   (fun p => m.yv (Switch.lift sub p))⟩,reg⟩

noncomputable def cost (A : V → Prop) (i j : V) : Nat :=
 if A i ∧ A j then 2 else 0

theorem delta (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (a : x ≠ y)
 (s : Sym E) (no : ¬ E x y) (A : V → Prop) :
 arcs vs (Add E x y) A A = arcs vs E A A + cost A x y := by
 have row (i) :
    inside vs (Add E x y) A i =
    inside vs E A i + (if A x ∧ A y then mark (fun j => j=x) i + mark (fun j => j=y) i else 0) := by
   let G := fun u v => A u ∧ E u v ∧ A v
   by_cases h : A x ∧ A y
   · have eq : (fun j => A i ∧ Add E x y i j ∧ A j) = Add G x y i := by
       funext j;apply propext
       constructor
       · rintro ⟨p,e|b,q⟩
         · exact .inl ⟨p,e,q⟩
         exact .inr b
       rintro (⟨p,e,q⟩|r)
       · exact ⟨p,.inl e,q⟩
       rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
       · exact ⟨h.1,.inr (.inl ⟨rfl,rfl⟩),h.2⟩
       exact ⟨h.2,.inr (.inr ⟨rfl,rfl⟩),h.1⟩
     unfold inside;rw [eq,if_pos h,← Nat.add_assoc]
     exact gain nd fin (E:=G) (fun _ _ e => ⟨e.2.2,s _ _ e.2.1,e.1⟩) a (fun e => no e.2.1) i
   rw [if_neg h,Nat.add_zero]
   unfold inside;congr 1;funext j;apply propext
   constructor
   · rintro ⟨p,e|r,q⟩
     · exact ⟨p,e,q⟩
     rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
     · exact False.elim (h ⟨p,q⟩)
     exact False.elim (h ⟨q,p⟩)
   exact fun m => ⟨m.1,.inl m.2.1,m.2.2⟩
 change total (inside vs (Add E x y) A) vs = total (inside vs E A) vs + _
 rw [funext row,addTotal]
 by_cases b : A x ∧ A y
 · simp only [cost,if_pos b,addTotal]
   have i := Tally.single nd (fin x)
   have j := Tally.single nd (fin y)
   unfold count at i j;omega
 simp only [cost,if_neg b]
 have z (l : List V) : total (fun _ => 0) l = 0 := by
   induction l with
   | nil => rfl
   | cons _ _ ih => exact (Nat.zero_add _).trans ih
 rw [z]

theorem deltaCut (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (a : x ≠ y)
 (s : Sym E) (e : E x y) (A : V → Prop) :
 arcs vs E A A = arcs vs (Cut E x y) A A + cost A x y := by
 have eq : Add (Cut E x y) x y = E := by
   funext i j;apply propext
   constructor
   · rintro (m|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
     · exact m.1
     · exact e
     exact s _ _ e
   intro m
   by_cases z : Pair x y i j
   · exact .inr z
   exact .inl ⟨m,z⟩
 have g := delta nd fin a (cutSym s) (fun m => m.2 (.inl ⟨rfl,rfl⟩)) A
 rw [eq] at g;exact g

theorem swapDelta (nd : vs.Nodup) (fin : ∀ i, i ∈ vs)
 (h : Regular vs side d k E) (hk : 3 ≤ k) (m : Move E side k x y u v) (A : V → Prop) :
 arcs vs (swap E x y u v) A A + cost A x y + cost A u v =
 arcs vs E A A + cost A x u + cost A y v := by
 have s := h.1.sym
 have nx : x ≠ y := fun e => h.1.bip _ _ m.xy (congrArg side e)
 have nu : u ≠ v := fun e => h.1.bip _ _ m.uv (congrArg side e)
 have a := separated hk m.xu
 have c := separated hk m.yu
 have f := separated hk m.yv
 let G := Cut E x y
 have sg : Sym G := cutSym s
 have guv : G u v := by
   refine ⟨m.uv,?_⟩
   rintro (⟨e,_⟩|⟨e,_⟩)
   · exact a.1 e.symm
   exact c.1 e.symm
 have first : ¬ Cut G u v x u := fun e => a.2 e.1.1
 have second : ¬ Add (Cut G u v) x u y v := by
   rintro (e|⟨l,_⟩|⟨l,_⟩)
   · exact f.2 e.1.1
   · exact nx l.symm
   exact c.1 l
 change arcs vs (Add (Add (Cut G u v) x u) y v) A A + _ + _ = _
 rw [delta nd fin f.1 (addSym (cutSym sg)) second,delta nd fin a.1 (cutSym sg) first,
     deltaCut nd fin nx s m.xy,deltaCut nd fin nu sg guv]
 omega

def Sparse (vs : List V) (E : V → V → Prop) (t : Nat) :=
 ∀ A, count vs A ≤ t → 0 < count vs A → 5*arcs vs E A A + 10 ≤ 11*count vs A

theorem partition (vs : List V) (D A : V → Prop)
 (closed : ∀ i j, E i j → (D i ↔ D j)) :
 count vs (fun i => A i ∧ D i) + count vs (fun i => A i ∧ ¬ D i) = count vs A ∧
 arcs vs E (fun i => A i ∧ D i) (fun i => A i ∧ D i) +
 arcs vs E (fun i => A i ∧ ¬ D i) (fun i => A i ∧ ¬ D i) = arcs vs E A A := by
 constructor
 · unfold count;rw [← addTotal];congr 1;funext i;by_cases z : D i <;> simp [mark,z]
 unfold arcs;rw [← addTotal];congr 1;funext i;rw [← addTotal];congr 1;funext j
 by_cases e : E i j
 · by_cases z : D i <;> simp [mark,e,← closed i j e,z]
 simp [mark,e]

theorem preserve (nd : vs.Nodup) (fin : ∀ i, i ∈ vs)
 (h : Regular vs side d k E) (hk : 3 ≤ k) (m : Move E side k x y u v)
 (closed : ∀ i j, E i j → (D i ↔ D j)) (dx : D x) (du : ¬ D u)
 (sp : Sparse vs E t) : Sparse vs (swap E x y u v) t := by
 intro A small pos
 have g := swapDelta nd fin h hk m A
 have old := sp A small pos
 by_cases b : cost A x u + cost A y v ≤ cost A x y + cost A u v
 · omega
 have dy := (closed _ _ m.xy).mp dx
 have dv := mt (closed _ _ m.uv).mpr du
 let B := fun i => A i ∧ D i
 let C := fun i => A i ∧ ¬ D i
 have p : 0 < count vs B ∧ 0 < count vs C := by
   by_cases a : A x ∧ A u
   · exact ⟨contains (fin x) B ⟨a.1,dx⟩,contains (fin u) C ⟨a.2,du⟩⟩
   by_cases l : A y ∧ A v
   · exact ⟨contains (fin y) B ⟨l.1,dy⟩,contains (fin v) C ⟨l.2,dv⟩⟩
   simp [cost,a,l] at b
 have cap : cost A x u + cost A y v ≤ cost A x y + cost A u v + 2 := by
   by_cases a : A x ∧ A u
   · by_cases l : A y ∧ A v
     · simp [cost,a.1,a.2,l.1,l.2]
     simp only [cost,if_pos a,if_neg l];omega
   simp only [cost,if_neg a];split <;> omega
 obtain ⟨e,f⟩ := partition vs D A closed
 change count vs B + count vs C = _ at e
 change arcs vs E B B + arcs vs E C C = _ at f
 have sb := sp B (by omega) p.1
 have sc := sp C (by omega) p.2
 omega

def Reach (E : V → V → Prop) (r : V) := Walk E (fun _ => True) r

theorem remote (cl : ∀ i j, E i j → (D i ↔ D j)) (a : D x) (b : ¬ D u) :
 Far E k x u := by
 intro n p
 apply False.elim;apply b;clear b
 induction p with
 | start => exact a
 | next _ e _ ih => exact (cl _ _ e).mp ih

theorem connect (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (r₀ : V)
 (hd : 2 ≤ d) (hk : 3 ≤ k) (h₀ : Regular vs side d k E) (s₀ : Sparse vs E t) :
 ∃ G, Regular vs side d k G ∧ Sparse vs G t ∧ Conn G (fun _ => True) := by
 let F := fun D => ∃ G r, Regular vs side d k G ∧ Sparse vs G t ∧ D = Reach G r
 obtain ⟨D,⟨⟨G,r,h,sp,eq⟩,maxi⟩,_⟩ :=
   Pieces.enlarge vs fin F (Reach E r₀) ⟨E,r₀,h₀,s₀,rfl⟩
 have sym := h.1.sym
 have cl (i j) (e : G i j) : D i ↔ D j := by
   rw [eq];exact ⟨fun p => .edge p e trivial,fun p => .edge p (sym _ _ e) trivial⟩
 have all : ∀ i, D i := by
   intro w
   apply Classical.byContradiction;intro nw
   have dr : D r := eq.symm ▸ (show Reach G r r from .refl trivial)
   have go (i) (m : D i) : Walk G D r i := by
     rw [eq] at m
     induction m with
     | refl => exact .refl dr
     | edge _ e _ ih => exact .edge ih e ((cl _ _ e).mp (by rw [eq];assumption))
   have co : Conn G D := fun i j a b => Critical.append (reverseWalk sym (go i a)) (go j b)
   obtain ⟨x,dx,free⟩ := noncut vs fin sym co ⟨r,dr⟩
   obtain ⟨f,hf⟩ := Examples.numbered vs nd (G x)
   obtain ⟨y,_,xy,fy⟩ := hf 0 (by rw [h.2];omega)
   obtain ⟨z,_,xz,fz⟩ := hf 1 (by rw [h.2];omega)
   have zy : z ≠ y := by intro e;rw [e] at fz;omega
   have zx : z ≠ x := fun e => h.1.bip _ _ xz (congrArg side e.symm)
   obtain ⟨_,ha⟩ := Examples.numbered vs nd (G w)
   obtain ⟨a,_,wa,_⟩ := ha 0 (by rw [h.2];omega)
   have na := mt (cl _ _ wa).mpr nw
   have orient : ∃ u v, ¬ D u ∧ ¬ D v ∧ G u v ∧ side x ≠ side u := by
     by_cases b : side x = side w
     · exact ⟨a,w,na,nw,sym _ _ wa,b ▸ h.1.bip _ _ wa⟩
     exact ⟨w,a,nw,na,wa,b⟩
   obtain ⟨u,v,nu,nv,uv,b⟩ := orient
   have dy := (cl _ _ xy).mp dx
   have m : Move G side k x y u v :=
     ⟨xy,uv,b,remote cl dx nu,remote cl dy nu,remote cl dy nv⟩
   let H := swap G x y u v
   have keep {i j} (p : D i) (e : G i j) (l : ¬ Pair x y i j) : H i j := by
     refine .inl (.inl ⟨⟨e,l⟩,?_⟩)
     rintro (⟨rfl,_⟩|⟨rfl,_⟩)
     · exact nu p
     exact nv p
   have root : Reach H x x := .refl trivial
   have rz : Reach H x z := by
     refine .edge root (keep dx xz ?_) trivial
     rintro (⟨_,e⟩|⟨_,e⟩)
     · exact zy e
     exact zx e
   have lift (i) (p : Walk G (fun j => D j ∧ j ≠ x) z i) : Reach H x i ∧ D i ∧ i ≠ x := by
     induction p with
     | refl a => exact ⟨rz,a⟩
     | edge _ e a ih =>
       refine ⟨.edge ih.1 (keep ih.2.1 e ?_) trivial,a⟩
       rintro (⟨l,_⟩|⟨_,l⟩)
       · exact ih.2.2 l
       exact a.2 l
   have sub (i) (p : D i) : Reach H x i := by
     by_cases e : i = x
     · exact e.symm ▸ root
     exact (lift i (free z i ⟨(cl _ _ xz).mp dx,zx⟩ ⟨p,e⟩)).1
   have same := maxi (Reach H x) ⟨H,x,changes nd fin h hk m,preserve nd fin h hk m cl dx nu sp,rfl⟩ sub
   apply nu;rw [same];exact .edge root (.inl (.inr (.inl ⟨rfl,rfl⟩))) trivial
 rw [eq] at all
 exact ⟨G,h,sp,fun i j _ _ => Critical.append (reverseWalk sym (all i)) (all j)⟩

-- b counts bad (graph, set) pairs at a single size s; M counts graphs.
theorem decay {b M n s r : Nat} (hd : 0 < d) (hn : 0 < n) (hr : s ≤ 20*r)
 (small : 12*d*(72*d)^20*s ≤ n)
 (bound : n^r*b ≤ (36*d)^s*(12*d*s)^r*M) : 2^s*b ≤ M := by
 have h : (72*d)^s ≤ ((72*d)^20)^r := by
   rw [← Nat.pow_mul];exact Nat.pow_le_pow_right (by omega) hr
 have l := Nat.mul_le_mul_right M (Nat.mul_le_mul_right ((12*d*s)^r) h)
 have w := Nat.mul_le_mul_right M (Nat.pow_le_pow_left small r)
 apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn : 0 < n^r)
 calc
   _ = 2^s*(n^r*b) := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
   _ ≤ _ := Nat.mul_le_mul_left _ bound
   _ = (72*d)^s*(12*d*s)^r*M := by
     rw [show 72*d = 2*(36*d) by omega,Nat.mul_pow 2];simp only [Nat.mul_assoc]
   _ ≤ _ := l
   _ ≤ _ := by simpa only [Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using w

open Girth Locality Repair
theorem connectedRepair {q : Nat} (nd : vs.Nodup) (fin : ∀ i, i ∈ vs) (r : V)
 (hq : 3 ≤ q) (hd : q < d) (h : Regular vs side d 10 E) (sp : Sparse vs E t) :
 ∃ G, Regular vs side d 10 G ∧ Conn G (fun _ => True) ∧
 (∀ A, count vs A ≤ t →
   ∃ c : V → Fin q, Exterior G A c ∧ ∀ f, Proper G f →
     count vs A ≤ (12 * volumeBound d 7) * count vs (Changed A c f)) ∧
 (∀ T, Cubic.Safe G q T → t < T.length) := by
 obtain ⟨G,g,s,c⟩ := connect nd fin r (by omega) (by decide : 3 ≤ 10) h sp
 refine ⟨G,g,c,Repair.uniform (L:=fun i => side i = true) vs nd fin g.1.sym ?_ ?_ hq hd g.2 t ?_⟩
 · intro i j e
   have b := g.1.bip i j e
   cases a : side i <;> cases l : side j <;> simp [a,l] at b ⊢
 · apply Switch.high g.1.sym
   intro i j e n p
   exact Nat.le_trans (by decide : 8 ≤ 10) (g.1.long i j e p)
 intro A ha
 by_cases z : 0 < count vs A
 · have := s A ha z;omega
 have f := splitEdges vs G g.2 A
 rw [show count vs A = 0 by omega,Nat.mul_zero] at f
 omega
end Splice
