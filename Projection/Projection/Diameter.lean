import Realize
namespace Census
open Width Transfer Classical Projection
variable {V C P : Type} {E : V → V → Prop} {D F : V → Prop} {x y : V} {n : Nat}
-- A simple unoriented path with two named endpoints, vertex set and edge length.
inductive Route (E : V → V → Prop) : V → V → (V → Prop) → Nat → Prop where
 | one (x) : Route E x x (fun v => v=x) 0
 | flip {x y D n} : Route E x y D n → Route E y x D n
 | add {x y z D n} : Route E x y D n → ¬D z → E z x →
    Route E z y (fun v => D v ∨ v=z) (n+1)
theorem delta (u : Universe V) {z : V} (h : ¬D z) (e : E x z) :
 deg u.xs E (fun v => D v ∨ v=z) x = deg u.xs E D x+1 := by
 unfold deg
 have eq : (fun v => E x v ∧ (D v ∨ v=z)) = (fun v => (E x v ∧ D v) ∨ v=z) := by
   funext v;apply propext
   by_cases g : v=z
   · subst v;simp [e]
   simp [g]
 rw [eq]
 exact plusPoint u (fun v => E x v ∧ D v) z (fun a => h a.2)
theorem routeBounds (u : Universe V) (T : Tree E) (h : Route E x y D n) :
 Bounded u E 3 D ∧ D x ∧ D y ∧ card u D=n+1 ∧
 deg u.xs E D x≤1 ∧ deg u.xs E D y≤1 ∧ (y=x → deg u.xs E D x=0) := by
 induction h with
 | one x =>
   have z : deg u.xs E (fun v => v=x) x=0 := by
     apply empty u; rintro v ⟨e,rfl⟩;exact T.loop _ e
   refine ⟨⟨?_,⟨x,rfl⟩,?_⟩,rfl,rfl,unique u x rfl (fun _ g => g),by omega,by omega,fun _ => z⟩
   · rintro i j rfl rfl; exact .refl rfl
   rintro v rfl;omega
 | flip _ ih =>
   obtain ⟨b,f,g,a,l,k,r⟩ := ih
   exact ⟨b,g,f,a,k,l,fun e => e.symm ▸ r e.symm⟩
 | @add x y z D n _ nz e ih =>
   obtain ⟨b,dx,dy,m,l,k,r⟩ := ih
   let U := fun v => D v ∨ v=z
   have fresh : deg u.xs E U z=1 := by
     apply unique u (p:=fun v => E z v ∧ U v) x ⟨e,.inl dx⟩
     rintro v ⟨t,a|g⟩
     · exact edgeOnly T b.1 _ _ _ nz a dx t e
     subst v;exact False.elim (T.loop _ t)
   have bump : deg u.xs E U x=deg u.xs E D x+1 := delta u nz (T.sym _ _ e)
   have other (v) (d : D v) (ne : v≠x) : deg u.xs E U v ≤ deg u.xs E D v := by
     apply mono;rintro w ⟨a,h|g⟩
     · exact ⟨a,h⟩
     subst w;exact False.elim (ne (edgeOnly T b.1 _ _ _ nz d dx (T.sym _ _ a) e))
   have cap : ∀ v,U v → deg u.xs E U v≤3-1 := by
     rintro v (d|g)
     · by_cases a : v=x
       · subst v;omega
       exact Nat.le_trans (other v d a) (b.2.2 v d)
     subst v;omega
   refine ⟨⟨growConn T b.1 z x dx e,⟨z,.inr rfl⟩,cap⟩,.inr rfl,.inl dy,?_,?_,?_,?_⟩
   · rw [plusPoint u D z nz,m]
   · exact Nat.le_of_eq fresh
   · by_cases a : y=x
     · subst y;rw [delta u nz (T.sym _ _ e),r rfl];omega
     exact Nat.le_trans (other y dy a) k
   intro g;exact False.elim (nz (g ▸ dy))
def OnPath (u : Universe V) (E : V → V → Prop) (D : V → Prop) :=
 ∃ x y n, Route E x y D n ∧ ∀ v,D v → v≠x → v≠y → 2≤deg u.xs E D v
theorem push (u : Universe V) (T : Tree E) (h : Route E x y D n)
 (inside : ∀ v,D v → v≠x → v≠y → 2≤deg u.xs E D v)
 {z : V} (nz : ¬D z) (e : E z x) : OnPath u E (fun v => D v ∨ v=z) := by
 obtain ⟨b,dx,dy,_⟩ := routeBounds u T h
 refine ⟨z,y,n+1,.add h nz e,?_⟩
 intro v m nv ny
 have d := m.resolve_right nv
 by_cases l : v=x
 · subst v;rw [delta u nz (T.sym _ _ e)]
   have edge : ∃ a,E x a ∧ D a := by
     have walk := b.1 y x dy dx
     cases walk with
     | refl => contradiction
     | @edge r _ w f _ =>
       refine ⟨r,T.sym _ _ f,?_⟩
       cases w <;> assumption
   have a : 0<deg u.xs E D x := (pos u _).mpr edge
   omega
 exact Nat.le_trans (inside v d l ny) (mono (fun w g => ⟨g.1,.inl g.2⟩))
theorem pathOfBound (u : Universe V) (T : Tree E) (b : Bounded u E 3 F) :
 OnPath u E F := by
 apply build u T b.1 b.2.1 (OnPath u E)
 · intro x _; exact ⟨x,x,0,.one x,fun _ e ne => False.elim (ne e)⟩
 rintro D sub _ ⟨x,y,n,h,k⟩ z v f nz d e
 by_cases a : v=x
 · subst v; exact push u T h k nz e
 by_cases g : v=y
 · subst v; exact push u T (.flip h) (fun i p r s => k i p s r) nz e
 have l : deg u.xs E D v < deg u.xs E F v :=
   strict (u.all z) (fun i m => ⟨m.1,sub i m.2⟩) (fun m => nz m.2) ⟨T.sym _ _ e,f⟩
 have := k v d a g
 have := b.2.2 v (sub v d)
 omega
def Maximum (u : Universe V) (E : V → V → Prop) (q h : Nat) :=
 (∃ F,Bounded u E q F ∧ card u F=h) ∧ ∀ F,Bounded u E q F → card u F≤h
theorem maximumExists (u : Universe V) (E : V → V → Prop) (T : Tree E) (q : Nat) (v : V) :
 ∃ h,Maximum u E q h := by
 let R := fun n => ∃ F,Bounded u E q F ∧ card u F=n
 have bd (D : V → Prop) : card u D≤u.xs.length := List.length_filter_le _ _
 have b : Bounded u E q (fun i => i=v) := by
   refine ⟨?_,⟨v,rfl⟩,?_⟩
   · rintro x y rfl rfl;exact .refl rfl
   rintro x rfl
   have z : deg u.xs E (fun i => i=x) x=0 := by
     apply empty u;rintro i ⟨e,rfl⟩;exact T.loop _ e
   omega
 obtain ⟨h,e,k⟩ := Extremal.boundedMax R _ ⟨_,bd _,_,b,rfl⟩
 exact ⟨h,e,fun F f => k _ (bd F) ⟨_,f,rfl⟩⟩
def Diameter (E : V → V → Prop) (d : Nat) :=
 (∃ x y D, Route E x y D d) ∧ ∀ x y D n,Route E x y D n → n≤d
theorem diameter (u : Universe V) (T : Tree E) {h : Nat} (m : Maximum u E 3 h) :
 ∃ d, Diameter E d ∧ h=d+1 := by
 obtain ⟨⟨F,b,e⟩,l⟩ := m
 obtain ⟨x,y,n,p,_⟩ := pathOfBound u T b
 have g := (routeBounds u T p).2.2.2.1
 refine ⟨n,⟨⟨x,y,F,p⟩,?_⟩,e.symm.trans g⟩
 intro i j D k a
 obtain ⟨w,_,_,r,_⟩ := routeBounds u T a
 have := l D w;omega
theorem connected (T : Tree E) : Conn E (fun _ => True) := by
 intro x y _ _
 apply byContradiction; intro no
 obtain ⟨i,j,p,k,e⟩ := T.cross (Walk E (fun _ => True) x) ⟨x,.refl trivial⟩ ⟨y,no⟩
 exact k (.edge p e trivial)
theorem subcubic (u : Universe V) (T : Tree E) {q h : Nat} (m : Maximum u E q h)
 (l : 4≤q) (d : ∀ x,deg u.xs E (fun _ => True) x≤3) : h=u.xs.length := by
 obtain ⟨⟨F,b,r⟩,w⟩ := m
 obtain ⟨v,_⟩ := b.2.1
 have t := w (fun _ => True) ⟨connected T,⟨v,trivial⟩,fun i _ => by have := d i;omega⟩
 have z : card u (fun _ => True)=u.xs.length := by simp [card,number]
 have g : card u F≤u.xs.length := List.length_filter_le _ _
 omega
theorem originalFormula (u : Universe V) (w : Universe C) (z : Universe P) (T : Tree E)
 (v : V) (a : C) (rich : Rich C) (q : 3≤w.xs.length) (atV : P → V)
 (orig : Original u E w.xs.length (ports z atV)) :
 ∃ h, Maximum u E w.xs.length h ∧
 (∀ r, express (relation E atV : (P → C) → Prop) (small r) ↔
    (w.xs.length-2)*h+2≤r) ∧
 (w.xs.length=3 → ∃ d, Diameter E d ∧ h=d+1 ∧ (w.xs.length-2)*h+2=d+3) ∧
 (4≤w.xs.length → (∀ x,deg u.xs E (fun _ => True) x≤3) → h=u.xs.length) := by
 obtain ⟨h,m⟩ := maximumExists u E T w.xs.length v
 refine ⟨h,m,?_,?_,subcubic u T m⟩
 · intro r; rw [treeWidth u w z T a rich q atV orig]
   constructor
   · intro l;obtain ⟨F,b,e⟩ := m.1;rw [←e];exact l _ b
   intro l B b
   exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (m.2 B b)) 2) l
 intro e
 rw [e] at m ⊢
 obtain ⟨d,g,f⟩ := diameter u T m
 exact ⟨d,g,f,by omega⟩
end Census
