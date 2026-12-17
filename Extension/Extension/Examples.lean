import Switch
namespace Examples
open Classical Expansion Switch Critical Girth Tally
variable {V W : Type} {E : V → V → Prop} {L vs : List V} {q k : Nat}

theorem attachND (d : L.Nodup) : L.attach.Nodup := by
 have aux {W : Type} (f : W → V) (l : List W) (a : (l.map f).Nodup) : l.Nodup := by
   induction l with
   | nil => simp
   | cons i l ih =>
     rw [List.map_cons,List.nodup_cons] at a
     exact List.nodup_cons.mpr ⟨fun m => a.1 (List.mem_map.mpr ⟨i,m,rfl⟩),ih a.2⟩
 exact aux (W:=Subtype (fun i => i ∈ L)) Subtype.val L.attach (by rwa [List.attach_map_subtype_val])

def twins (l : List V) := l.bind (fun i => [(i,false),(i,true)])
theorem twinsMem (l : List V) (x : V × Bool) : x ∈ twins l ↔ x.1 ∈ l := by
 obtain ⟨v,b⟩ := x
 cases b <;> simp [twins,List.mem_bind]
theorem twinsND (d : L.Nodup) : (twins L).Nodup := by
 induction L with
 | nil => simp [twins]
 | cons i l ih =>
   obtain ⟨a,b⟩ := List.nodup_cons.mp d
   change ((i,false)::(i,true)::twins l).Nodup
   simp [List.nodup_cons,twinsMem,a,ih b]
theorem twinsSize (l : List V) : (twins l).length = 2*l.length := by
 induction l with
 | nil => rfl
 | cons i l ih =>
   change ((i,false)::(i,true)::twins l).length = _
   simp [ih];omega
theorem twinsCount (l : List V) (b : Bool) : count (twins l) (fun i => i.2 = b) = l.length := by
 induction l with
 | nil => rfl
 | cons i l ih =>
   change mark _ (i,false) + (mark _ (i,true) + count (twins l) _) = _
   rw [ih];cases b <;> simp [mark,Nat.add_comm]

theorem numbered (l : List V) (nd : l.Nodup) (P : V → Prop) :
 ∃ f : V → Nat, ∀ i, i < count l P → ∃ x, x ∈ l ∧ P x ∧ f x = i := by
 induction l with
 | nil => exact ⟨fun _ => 0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
 | cons u l ih =>
   obtain ⟨a,d⟩ := List.nodup_cons.mp nd
   obtain ⟨f,s⟩ := ih d
   refine ⟨fun x => if x = u then count l P else f x,?_⟩
   intro i h
   change i < mark P u + count l P at h
   by_cases b : i < count l P
   · obtain ⟨x,m,p,e⟩ := s i b
     have xu : x ≠ u := fun eq => a (eq ▸ m)
     exact ⟨x,List.mem_cons_of_mem _ m,p,by simpa [xu] using e⟩
   unfold mark at h;split at h
   · exact ⟨u,by simp,by assumption,by simp;omega⟩
   omega

theorem surj {x : V} (nd : vs.Nodup) (pos : 0 < q) (eq : count vs (E x) = q) :
 ∃ p : V → Fin q, ∀ i, ∃ y, E x y ∧ p y = i := by
 obtain ⟨f,s⟩ := numbered vs nd (E x)
 refine ⟨fun y => if h : f y < q then ⟨f y,h⟩ else ⟨0,pos⟩,?_⟩
 intro i
 obtain ⟨y,_,e,m⟩ := s i.val (eq.symm ▸ i.isLt)
 refine ⟨y,e,?_⟩
 have b : f y < q := m.symm ▸ i.isLt
 simp only [dif_pos b];exact Fin.ext m

theorem listCount (l : List V) (P : V → Prop) :
 (l.filter fun i => decide (P i)).length = count l P := by
 unfold count;induction l with
 | nil => rfl
 | cons i l ih => by_cases a : P i <;> simp [total,mark,a,ih,Nat.add_comm]

theorem restrictCount (nd : vs.Nodup) (d : L.Nodup) (fin : ∀ i, i ∈ vs)
 (P : V → Prop) (sub : ∀ i, P i → i ∈ L) :
 count L.attach (fun i => P i.val) = count vs P := by
 have e : count L.attach (fun i => P i.val) = count L P := by
   have eq := sumMap L.attach Subtype.val (mark P)
   rw [List.attach_map_subtype_val] at eq
   exact eq.symm
 rw [e];apply Nat.le_antisymm
 · clear sub e
   induction L generalizing P with
   | nil => exact Nat.zero_le _
   | cons i l ih =>
     obtain ⟨a,b⟩ := List.nodup_cons.mp d
     change mark P i + count l P ≤ _
     by_cases h : P i
     · have eq : count l P = count l (fun j => P j ∧ j ≠ i) := by
         unfold count
         have aux (M : List V) (m : i ∉ M) :
             total (mark P) M = total (mark (fun j => P j ∧ j ≠ i)) M := by
           induction M with
           | nil => rfl
           | cons j M prev =>
             simp at m
             rw [total,total,prev m.2]
             simp [mark,Ne.symm m.1]
         exact aux l a
       rw [eq,show mark P i = 1 from if_pos h]
       have := ih b (fun j => P j ∧ j ≠ i)
       have := remove nd (fin i) h
       omega
     rw [show mark P i = 0 from if_neg h,Nat.zero_add];exact ih b P
 rw [← listCount L P]
 exact Tally.bound nd fin _ (fun i m => List.mem_filter.mpr ⟨sub i m,decide_eq_true m⟩)

def GraphWitness (q k N : Nat) :=
 ∃ (A : Type) (l : List A) (F : A → A → Prop) (side : A → Bool),
   l.Nodup ∧ (∀ i, i ∈ l) ∧ 0 < l.length ∧ l.length ≤ N ∧
   Sym F ∧ (∀ i, ¬ F i i) ∧ Bip side F ∧ Conn F (fun _ => True) ∧
   (∀ i, count l (F i) = q) ∧ High F k ∧ (∃ c : A → Fin q, Proper F c) ∧
   ∀ S, Cubic.Safe F q S → k-3 ≤ S.length

theorem takeComponent {side : V → Bool} (nd : vs.Nodup) (fin : ∀ i, i ∈ vs)
 (o : V) (h : Good vs side q k E) (eq : ∀ i, count vs (E i) = q) (hq : 3 ≤ q) :
 GraphWitness q k vs.length := by
 obtain ⟨M,t,sub,cut⟩ := component vs (Growth.root (E:=E) o) (fun i _ => fin i)
 let A := {v // v ∈ M}
 let F := fun i j : A => E i.val j.val
 let b := fun i : A => side i.val
 have s : Sym F := fun _ _ e => h.sym _ _ e
 have bp : Bip b F := fun _ _ e => h.bip _ _ e
 have loop (i) : ¬ F i i := fun e => bp _ _ e rfl
 have d : M.Nodup := by
   clear sub cut loop bp s
   induction t with
   | root => simp
   | add _ n _ _ ih => exact List.nodup_cons.mpr ⟨n,ih⟩
 have dn := attachND d
 have fi (i : A) : i ∈ M.attach := List.mem_attach M i
 obtain ⟨r,mr,w⟩ := reachOrder (F:=fun i => i ∈ M) h.sym t (fun _ a => a)
 have walk (j : A) : Walk F (fun _ => True) ⟨r,mr⟩ j := by
   have aux {v} (p : Walk E (fun i => i ∈ M) r v) (m : v ∈ M) :
       Walk F (fun _ => True) ⟨r,mr⟩ ⟨v,m⟩ := by
     induction p with
     | refl => exact .refl trivial
     | edge path e _ ih => exact .edge (ih (Breadth.lastIn path)) e trivial
   exact aux (w j.val j.property) j.property
 have co : Conn F (fun _ => True) :=
   fun i j _ _ => Critical.append (reverseWalk s (walk i)) (walk j)
 have deg (i : A) : count M.attach (F i) = q := by
   refine (restrictCount nd d fin (E i.val) ?_).trans (eq i.val)
   intro j e
   exact byContradiction fun m => cut j ⟨m,i.val,i.property,h.sym _ _ e⟩ (fin j)
 have lng : Long F k := by
   intro i j e n path
   apply h.long i.val j.val e (n:=n)
   have project {z : A} {l} (p : Path (Cut F i j) i z l) :
       Path (Cut E i.val j.val) i.val z.val l := by
     induction p with
     | start => exact .start trivial
     | next _ a _ ih =>
       refine .next ih ⟨a.1,fun bad => a.2 ?_⟩ trivial
       rcases bad with ⟨p1,p2⟩|⟨p1,p2⟩
       · exact .inl ⟨Subtype.ext p1,Subtype.ext p2⟩
       exact .inr ⟨Subtype.ext p1,Subtype.ext p2⟩
   exact project path
 have hi : High F k := high s lng
 have size (i) : ∃ f : A → Fin q, Partial.Small (F i) f := by
   obtain ⟨f,a⟩ := Tally.index M.attach (F i) (by omega : 0 < q) (Nat.le_of_eq (deg i))
   exact ⟨f,⟨fun x y => a x y (fi x) (fi y)⟩⟩
 have col : ∃ c : A → Fin q, Proper F c := by
   refine ⟨fun i => if b i then ⟨1,by omega⟩ else ⟨0,by omega⟩,?_⟩
   intro i j e a
   have := bp i j e
   have v := congrArg Fin.val a
   cases u : b i <;> cases z : b j <;> simp [u,z] at this v
 have pos : 0 < M.length := by cases M with
   | nil => simp at mr
   | cons => simp
 exact ⟨A,M.attach,F,b,dn,fi,by rw [List.length_attach];exact pos,by rw [List.length_attach];exact Girth.bound t vs sub,
   s,loop,bp,co,deg,hi,col,Cubic.girthBound M.attach fi s loop size
     (fun i => surj dn (by omega) (deg i)) hq hi⟩

theorem construction (hq : 3 ≤ q) (hk : 3 ≤ k) (m : Nat) (big : (q+1)^k < m) :
 GraphWitness q k (2*m) := by
 let l := List.range m
 let U := l.attach
 let vs := twins U
 let side := fun i : {x // x ∈ l} × Bool => i.2
 have nd := twinsND (attachND (List.nodup_range m))
 have fin (i) : i ∈ vs := (twinsMem U i).mpr (List.mem_attach l _)
 have len : vs.length = 2*m := by
   rw [twinsSize,List.length_attach,List.length_range]
 have z : 0 ∈ l := List.mem_range.mpr (by omega)
 have bal (t) : count vs (fun i => side i = t) = count vs (fun i => side i = (!t)) :=
   (twinsCount U t).trans (twinsCount U (!t)).symm
 obtain ⟨E,h,e⟩ := regular (vs:=vs) nd fin bal hk (q:=q) (by omega)
 rw [← len]
 exact takeComponent nd fin (⟨0,z⟩,false) h e hq

theorem lower (hq : 3 ≤ q) (hk : 5 ≤ k) {N : Nat} (room : 2*((q+1)^k+1) ≤ N) :
 GraphWitness q k N := by
 obtain ⟨A,l,E,b,nd,fin,pos,sz,rest⟩ := construction hq (show 3 ≤ k by omega) ((q+1)^k+1) (by omega)
 exact ⟨A,l,E,b,nd,fin,pos,by omega,rest⟩
end Examples
