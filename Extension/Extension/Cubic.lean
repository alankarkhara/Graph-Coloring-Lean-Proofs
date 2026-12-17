import Critical
namespace Cubic
open Classical Critical Girth
variable {V : Type} {E : V → V → Prop} {D : V → Prop} {T : List V}
 {g : Nat} {c : V → Fin 3} {x y z : V}
def Free (E : V → V → Prop) (D : V → Prop) (x : V) :=
 Conn E (fun u => D u ∧ u ≠ x)

theorem endSet (vs : List V) (fin : ∀ v, v ∈ vs) (sym : ∀ i j, E i j → E j i)
 (co : Conn E D) (r : V) (dr : D r) (R : V → Prop) (nr : ¬ R r) (sub : ∀ u, R u → D u)
 (ne : ∃ u, R u) (outside : ∀ u, D u → ¬ R u → Walk E (fun v => D v ∧ ¬ R v) r u)
 (gate : ∃ a, ∀ i j, R i → D j → E i j → R j ∨ j = a) :
 ∃ A : V → Prop, (∃ u, A u) ∧ (∀ i, A i → D i ∧ Free E D i) ∧
   ∃ a, ∀ i j, A i → D j → E i j → A j ∨ j = a := by
 by_cases done : ∀ i, R i → Free E D i
 · exact ⟨R,ne,fun i m => ⟨sub i m,done i m⟩,gate⟩
 simp only [not_forall,not_imp] at done
 obtain ⟨i,ri,cut⟩ := done
 let P := fun v => D v ∧ v ≠ i
 let W := Walk E P r
 let A := fun v => P v ∧ ¬ W v
 have start : W r := .refl ⟨dr,fun eq => nr (eq.symm ▸ ri)⟩
 have small (v) (a : A v) : R v := by
   apply byContradiction;intro nv
   apply a.2
   have p := outside v a.1.1 nv
   clear a nv
   induction p with
   | refl => exact start
   | edge _ e m ih => exact .edge ih e ⟨m.1,fun eq => m.2 (eq.symm ▸ ri)⟩
 have someA : ∃ u, A u := by
   apply byContradiction;intro no
   have all (u) (p : P u) : W u := byContradiction fun b => no ⟨u,p,b⟩
   exact cut (fun u v a b => Critical.append (reverseWalk sym (all u a)) (all v b))
 have out (v) (d : D v) (n : ¬ A v) : Walk E (fun w => D w ∧ ¬ A w) r v := by
   have lift {u} (p : W u) : Walk E (fun w => D w ∧ ¬ A w) r u := by
     induction p with
     | refl => exact .refl ⟨dr,fun t => t.2 start⟩
     | edge path e m ih => exact .edge ih e ⟨m.1,fun t => t.2 (.edge path e m)⟩
   by_cases vi : v = i
   · subst v
     have dich {u} (p : Walk E D r u) : W u ∨ Walk E (fun w => D w ∧ ¬ A w) r i := by
       induction p with
       | refl => exact .inl start
       | @edge b j _ e m ih =>
         rcases ih with w|a
         · by_cases ji : j = i
           · subst j;exact .inr (.edge (lift w) e ⟨m,n⟩)
           exact .inl (.edge w e ⟨m,ji⟩)
         exact .inr a
     rcases dich (co r i dr d) with w|a
     · cases w with
       | refl m => exact False.elim (m.2 rfl)
       | edge _ _ m => exact False.elim (m.2 rfl)
     exact a
   exact lift (byContradiction fun b => n ⟨⟨d,vi⟩,b⟩)
 have edge (u v) (a : A u) (d : D v) (e : E u v) : A v ∨ v = i := by
   by_cases eq : v = i
   · exact .inr eq
   exact .inl ⟨⟨d,eq⟩,fun w => a.2 (.edge w (sym _ _ e) a.1)⟩
 exact endSet vs fin sym co r dr A (fun t => t.2 start) (fun _ t => t.1.1) someA out ⟨i,edge⟩
termination_by (vs.filter (fun v => decide (R v))).length
decreasing_by exact shrink vs A R small i (fin i) ri (fun t => t.1.2 rfl)

theorem triangle (k : Core E T c D) (h : High E g) (hg : 3 < g)
 {v i j} (ei : E v i) (ej : E v j) (ij : E i j) : False := by
 apply independent h (.root v) (by simpa using hg)
   ⟨by simp;intro eq;subst i;exact k.loop v ei,v,by simp,k.sym _ _ ei⟩
   ⟨by simp;intro eq;subst j;exact k.loop v ej,v,by simp,k.sym _ _ ej⟩ ij
 intro eq;subst j;exact k.loop i ij

theorem square (k : Core E T c D) (h : High E g) (hg : 4 < g)
 {v i j l} (vi : E v i) (ij : E i j) (jl : E j l) (lv : E l v)
 (vj : v ≠ j) (il : i ≠ l) : False := by
 have t : Growth E [j,i,v] := .add (.add (.root v)
   (by simp;intro eq;subst i;exact k.loop v vi) (by simp) (k.sym _ _ vi))
   (by simp [Ne.symm vj];intro eq;subst j;exact k.loop i ij) (List.mem_cons_self ..) (k.sym _ _ ij)
 have lj : l ≠ j := by intro eq;subst l;exact k.loop j jl
 have ln : l ≠ v := by intro eq;subst l;exact k.loop v lv
 exact vj (h t (by simpa using hg) (by simp [lj,ln,Ne.symm il]) (by simp) (by simp) lv (k.sym _ _ jl))

theorem step (k : Core E T c D) (far : ∀ u, D u → Far E T u) (h : High E g) (t : Growth E T)
 (n : T.length + 3 < g) (dx : D x) (avoid : V) : ∃ y, D y ∧ E x y ∧ y ≠ avoid := by
 obtain ⟨p,hp⟩ := start k dx
 let u := fun i => choose (cover k hp i)
 have m (i) : E x (u i) ∧ (D (u i) ∨ Rim E T (u i)) ∧ p (u i) = i := choose_spec (cover k hp i)
 apply byContradiction;intro no
 have rim (i) (ne : p avoid ≠ i) : Rim E T (u i) :=
   (m i).2.1.resolve_left (fun d => no ⟨u i,d,(m i).1,fun e => ne (e ▸ (m i).2.2)⟩)
 have clash (i j) (a : p avoid ≠ i) (b : p avoid ≠ j) (ij : i ≠ j) : False := by
   have eq := uniqueContact h t n k.sym (far x dx) (rim i a) (rim j b) (m i).1 (m j).1
   exact ij ((m i).2.2.symm.trans ((congrArg p eq).trans (m j).2.2))
 by_cases a : p avoid = 0
 · exact clash 1 2 (by omega) (by omega) (by decide)
 by_cases b : p avoid = 1
 · exact clash 0 2 a (by omega) (by decide)
 exact clash 0 1 a b (by decide)

theorem contact (k : Core E T c D) (h : High E g) (hg : 3 < g)
 (dx : D x) (fr : Free E D x) : ∃ b, Rim E T b ∧ E x b := by
 obtain ⟨p,hp⟩ := start k dx
 apply byContradiction;intro no
 have get (i) : ∃ y, E x y ∧ D y ∧ p y = i := by
   obtain ⟨y,e,m,a⟩ := cover k hp i
   exact ⟨y,e,m.resolve_right (fun r => no ⟨y,r,e⟩),a⟩
 obtain ⟨a,ea,da,pa⟩ := get 0
 obtain ⟨b,eb,db,pb⟩ := get 1
 obtain ⟨d,ed,dd,pd⟩ := get 2
 have eq := noThree h hg k dx fr da db dd ea eb ed
   (by intro e;subst b;omega) (by intro e;subst d;omega)
 subst d;omega

theorem equalColor (k : Core E T c D) (far : ∀ u, D u → Far E T u) (h : High E g) (t : Growth E T)
 (n : T.length + 3 < g) (dx : D x) (dy : D y) (fr : Free E D x)
 (xy : E x y) {a b} (ra : Rim E T a) (rb : Rim E T b) (xa : E x a) (yb : E y b) :
 c a = c b := by
 obtain ⟨p,hp⟩ := start k dx
 obtain ⟨z,xz,m,eq⟩ := cover k hp (c b)
 rcases m with dz|rz
 · have yz : y ≠ z := by
     intro e;subst z
     exact hp.1.1 y ⟨dy,by intro e;subst y;exact k.loop x xy⟩ b rb yb eq
   have ne {u} (e : E x u) : u ≠ x := by intro a;subst u;exact k.loop x e
   obtain ⟨u,v,iu,iv,yu,zv,w⟩ := linked k dx dy xy xz yz
     (fun _ _ _ _ => triangle k h (by omega)) (fr y z ⟨dy,ne xy⟩ ⟨dz,ne xz⟩)
   obtain ⟨_,f,hf,fy,_⟩ := exchange k dx dy dz xy xz yz
     (R:=Interior E D x) (fun _ m => m) iu iv yu zv w hp
   exact False.elim (hf.1.1 y ⟨dy,ne xy⟩ b rb yb (fy.trans eq))
 have az := uniqueContact h t n k.sym (far x dx) ra rz xa xz
 subst z;exact (hp.2 a ra).symm.trans eq

theorem fourPath (k : Core E T c D) (far : ∀ u, D u → Far E T u) (h : High E g) (t : Growth E T)
 (n : T.length + 3 < g) (hg : 4 < g) (vs : List V) (fin : ∀ v, v ∈ vs)
 (co : Conn E D) (ne : ∃ u, D u) :
 ∃ a b d e, (D a ∧ Free E D a) ∧ (D b ∧ Free E D b) ∧ (D d ∧ Free E D d) ∧
 (D e ∧ Free E D e) ∧ E a b ∧ E b d ∧ E d e ∧ a ≠ d ∧ b ≠ e := by
 obtain ⟨r,dr⟩ := ne
 obtain ⟨j,dj,_,jr⟩ := step k far h t n dr r
 obtain ⟨A,⟨s,ms⟩,info,z,gate⟩ := endSet vs fin k.sym co r dr
   (fun v => D v ∧ v ≠ r) (fun a => a.2 rfl) (fun _ m => m.1) ⟨j,dj,jr⟩
   (by intro u d m;have eq : u = r := byContradiction (fun e => m ⟨d,e⟩)
       subst u;exact .refl ⟨dr,m⟩)
   ⟨r,fun _ v _ dv _ => by by_cases e : v = r;exact .inr e;exact .inl ⟨dv,e⟩⟩
 have first : ∃ a, A a ∧ (E a z ∨ ∀ v, A v → ¬ E v z) := by
   by_cases b : ∃ v, A v ∧ E v z
   · obtain ⟨v,m,e⟩ := b;exact ⟨v,m,.inl e⟩
   exact ⟨s,ms,.inr (fun v m e => b ⟨v,m,e⟩)⟩
 obtain ⟨a,ma,f⟩ := first
 obtain ⟨b,db,ab,bz⟩ := step k far h t n (info a ma).1 z
 have mb := (gate a b ma db ab).resolve_right bz
 obtain ⟨d,dd,bd,da⟩ := step k far h t n db a
 have md := (gate b d mb dd bd).resolve_right (by
   intro eq;subst d
   rcases f with az|no
   · exact triangle k h (by omega) ab az bd
   exact no b mb bd)
 obtain ⟨e,de,ed,eb⟩ := step k far h t n dd b
 have me := (gate d e md de ed).resolve_right (by
   intro eq;subst e
   rcases f with az|no
   · exact square k h hg ab bd ed (k.sym _ _ az) (Ne.symm da) bz
   exact no d md ed)
 exact ⟨a,b,d,e,info _ ma,info _ mb,info _ md,info _ me,ab,bd,ed,Ne.symm da,Ne.symm eb⟩

theorem adjacent (k : Core E T c D) (far : ∀ u, D u → Far E T u) (h : High E g) (hg : 3 < g)
 {L : List V} (t : Growth E L) (n : L.length + 4 < g) (sub : L ⊆ T)
 (dx : D x) (dy : D y) (xy : E x y) {a b} (ra : Rim E T a) (rb : Rim E T b)
 (xa : E x a) (yb : E y b) (la : Rim E L a) (lb : Rim E L b) : False := by
 have ba : b ≠ a := by intro eq;subst b;exact triangle k h hg xy xa yb
 obtain ⟨u,mu,au⟩ := la.2
 obtain ⟨v,mv,bv⟩ := lb.2
 have w : Growth E (b::a::L) := .add (.add t la.1 mu au) (by simp [ba,lb.1])
   (List.mem_cons_of_mem _ mv) bv
 have out (i) (d : D i) : i ∉ b::a::L := by
   have f := far i d
   simp only [List.mem_cons,not_or]
   exact ⟨fun eq => f.2 (eq.symm ▸ rb),fun eq => f.2 (eq.symm ▸ ra),fun m => f.1 (sub m)⟩
 exact independent h w (by simp;omega) ⟨out x dx,a,by simp,xa⟩ ⟨out y dy,b,by simp,yb⟩
   xy (by intro eq;subst y;exact k.loop x xy)

def Fresh (E : V → V → Prop) (T : List V) (c : V → Fin 3) :=
 ∃ v L, T = v::L ∧ ∀ i j, E v i → E v j → c i = c j → i = j

theorem cubicLists (vs : List V) (fin : ∀ v, v ∈ vs)
 (sym : ∀ i j, E i j → E j i) (loop : ∀ i, ¬ E i i)
 (size : ∀ i, ∃ idx : V → Fin 3, Partial.Small (E i) idx)
 (h : High E g) (t : Growth E T) (n : T.length + 3 < g)
 (fresh : Fresh E T c) : Lists E T c := by
 apply byContradiction;intro bad
 obtain ⟨D,k,far,co,ne⟩ := obtainCore vs fin sym loop size bad
 have hg : 4 < g := by cases t <;> simp at n <;> omega
 obtain ⟨a,b,d,e,⟨da,fa⟩,⟨db,fb⟩,⟨dd,fd⟩,⟨de,fe⟩,ab,bd,ed,ad,be⟩ :=
   fourPath k far h t n hg vs fin co ne
 obtain ⟨i,ri,ai⟩ := contact k h (by omega) da fa
 obtain ⟨j,rj,bj⟩ := contact k h (by omega) db fb
 obtain ⟨l,rl,dl⟩ := contact k h (by omega) dd fd
 obtain ⟨m,rm,em⟩ := contact k h (by omega) de fe
 have ij := equalColor k far h t n da db fa ab ri rj ai bj
 have jl := equalColor k far h t n db dd fb bd rj rl bj dl
 have lm := equalColor k far h t n dd de fd ed rl rm dl em
 obtain ⟨v,L,rfl,inj⟩ := fresh
 have hit {x y u w} (dx : D x) (dy : D y) (xy : E x y)
     (ru : Rim E (v::L) u) (rw : Rim E (v::L) w) (xu : E x u) (yw : E y w) :
     E v u ∨ E v w := by
   apply byContradiction; intro no
   have tail {z} (rz : Rim E (v::L) z) (nz : ¬ E v z) : Rim E L z := by
     obtain ⟨p,mp,zp⟩ := rz.2
     refine ⟨fun q => rz.1 (List.mem_cons_of_mem _ q),p,?_,zp⟩
     exact (List.mem_cons.mp mp).resolve_left (fun eq => nz (eq ▸ sym _ _ zp))
   have tu := tail ru (fun e => no (.inl e))
   have tw := tail rw (fun e => no (.inr e))
   cases t with
   | root => obtain ⟨_,p,_⟩ := tu.2;simp at p
   | add t _ _ _ =>
     exact adjacent k far h (by omega) t (by simp at n;omega)
       (fun _ m => List.mem_cons_of_mem _ m) dx dy xy ru rw xu yw tu tw
 have apart {x y z u w} (dy : D y) (xy : E x y) (yz : E y z) (xz : x ≠ z)
     (ru : Rim E (v::L) u) (xu : E x u) (zw : E z w) (eq : c u = c w)
     (vu : E v u) (vw : E v w) : False := by
   have uw := inj u w vu vw eq
   subst w
   exact square k h hg xy yz zw (sym _ _ xu) xz (fun eq => (far y dy).2 (eq.symm ▸ ru))
 rcases hit db dd bd rj rl bj dl with vj|vl
 · rcases hit dd de ed rl rm dl em with vl|vm
   · have eq := inj j l vj vl jl
     subst l;exact triangle k h (by omega) bd bj dl
   exact apart dd bd ed be rj bj em (jl.trans lm) vj vm
 rcases hit da db ab ri rj ai bj with vi|vj
 · exact apart db ab bd ad ri ai dl (ij.trans jl) vi vl
 have eq := inj j l vj vl jl
 subst l;exact triangle k h (by omega) bd bj dl

theorem freshLabels {L : List V} (size : ∀ i, ∃ idx : V → Fin 3, Partial.Small (E i) idx) (h : High E g) (sym : ∀ x y, E x y → E y x)
 (loop : ∀ x, ¬ E x x) (reg : ∀ x, ∃ p : V → Fin 3, ∀ a, ∃ y, E x y ∧ p y = a)
 (t : Growth E L) (n : L.length + 1 < g) : ∃ c : V → Fin 3, Fresh E L c ∧ Stops E L c := by
 cases t with
 | root x =>
   obtain ⟨p,hp⟩ := reg x
   obtain ⟨_,sm⟩ := size x
   refine ⟨p,⟨x,[],rfl,Partial.unique sm p hp⟩,?_⟩
   intro f ok fix
   obtain ⟨y,e,k⟩ := hp (f x)
   exact ok x y (by simp) e ((fix y ⟨by simp; intro eq; subst y; exact loop x e,
     x,by simp,sym _ _ e⟩).trans k).symm
 | @add x y L t nx hy e =>
   simp only [List.length_cons] at n
   obtain ⟨c,hc⟩ := labels h sym loop reg t (by omega)
   obtain ⟨p,hp⟩ := reg x
   let s := Audit.swap (p y) (c x)
   let d := fun z => if E x z then s (p z) else c z
   refine ⟨d,⟨x,L,rfl,?_⟩,?_⟩
   · intro i j ei ej eq
     obtain ⟨_,sm⟩ := size x
     apply Partial.unique sm p hp i j ei ej
     simp only [d,if_pos ei,if_pos ej] at eq
     have k := congrArg s eq
     simpa only [s,Audit.undo] using k
   intro f ok fix
   have forced : f x = c x := by
     obtain ⟨z,ez,k⟩ := hp (s (f x))
     have eq : s (p z) = f x := by rw [k]; exact Audit.undo _ _ _
     by_cases hz : z ∈ L
     · have zy := h t (by omega) nx hz hy ez e
       subst z
       simpa [s,Audit.swap] using eq.symm
     · have r : Rim E (x::L) z :=
         ⟨by simp [hz]; intro u; subst z; exact loop x ez,x,by simp,sym _ _ ez⟩
       exact False.elim (ok x z (by simp) ez ((fix z r).trans (by simp only [d,if_pos ez,eq])).symm)
   apply hc f (fun u v hu => ok u v (List.mem_cons_of_mem _ hu))
   intro z rz
   by_cases zx : z = x
   · subst z; exact forced
   obtain ⟨v,hv,ev⟩ := rz.2
   have no : ¬ E x z := fun ex => independent h t (by omega) ⟨nx,y,hy,e⟩ rz ex (Ne.symm zx)
   exact (fix z ⟨by simp [zx,rz.1],v,List.mem_cons_of_mem _ hv,ev⟩).trans (if_neg no)

theorem obstruction {q : Nat} (vs : List V) (fin : ∀ v, v ∈ vs)
 (sym : ∀ i j, E i j → E j i) (loop : ∀ i, ¬ E i i)
 (size : ∀ i, ∃ idx : V → Fin q, Partial.Small (E i) idx)
 (reg : ∀ i, ∃ p : V → Fin q, ∀ a, ∃ y, E i y ∧ p y = a)
 (hq : 3 ≤ q) (h : High E g) (S : List V) (ne : ∃ x, x ∈ S) (n : S.length + 3 < g) :
 ∃ d : V → Fin q, Outside E S d ∧ ¬ ∃ f, Proper E f ∧ ∀ x, x ∉ S → f x = d x := by
 by_cases big : 4 ≤ q
 · exact fourObstruction vs fin sym loop size reg big h S ne n
 have eq : q = 3 := by omega
 subst q
 obtain ⟨x,hx⟩ := ne
 obtain ⟨L,t,sub,cut⟩ := component S (Growth.root (E:=E) x) (by
   intro y hy; simp at hy; exact hy.symm ▸ hx)
 have b := bound t S sub
 obtain ⟨p,fresh,stop⟩ := freshLabels size h sym loop reg t (by omega)
 have m : L.length + 3 < g := by omega
 obtain ⟨d,ok,fix⟩ := (glue h sym loop t m p).mp (cubicLists vs fin sym loop size h t m fresh)
 refine ⟨d,fun u v a b => ok u v (fun k => a (sub k)) (fun k => b (sub k)),?_⟩
 rintro ⟨f,pr,w⟩
 exact stop f (fun u v _ => pr u v) (fun u r => (w u (cut u r)).trans (fix u r))

def Safe (E : V → V → Prop) (q : Nat) (S : List V) :=
 (∃ x, x ∈ S) ∧ ∀ d : V → Fin q, Outside E S d →
   ∃ f, Proper E f ∧ ∀ x, x ∉ S → f x = d x

theorem girthBound {q : Nat} (vs : List V) (fin : ∀ v, v ∈ vs)
 (sym : ∀ i j, E i j → E j i) (loop : ∀ i, ¬ E i i)
 (size : ∀ i, ∃ idx : V → Fin q, Partial.Small (E i) idx)
 (reg : ∀ i, ∃ p : V → Fin q, ∀ a, ∃ y, E i y ∧ p y = a)
 (hq : 3 ≤ q) (h : High E g) (S : List V) (safe : Safe E q S) :
 g - 3 ≤ S.length := by
 apply byContradiction;intro small
 obtain ⟨d,ok,no⟩ := obstruction vs fin sym loop size reg hq h S safe.1 (by omega)
 exact no (safe.2 d ok)
end Cubic
