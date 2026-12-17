import Expansion
import Locality
namespace Obstacle
open Classical Partial Locality
variable {V : Type} {E : V → V → Prop} {S : V → Prop}
def Supply (P : V → Prop) (n : Nat) :=
 ∃ f : Fin n → V, (∀ i, P (f i)) ∧ ∀ i j, f i = f j → i = j
def Few (P : V → Prop) := ∀ a b, P a → P b → a = b
theorem discard {P : V → Prop} {n : Nat} (s : Supply P (n+1)) (B : V → Prop)
 (one : Few (fun x => P x ∧ B x)) : Supply (fun x => P x ∧ ¬ B x) n := by
 obtain ⟨f,p,h⟩ := s
 let u := fun i : Fin n => (⟨i.val,by omega⟩ : Fin (n+1))
 let z : Fin (n+1) := ⟨n,by omega⟩
 have ne (i) : u i ≠ z := by intro e; have := congrArg Fin.val e; dsimp [u,z] at this;omega
 let g := fun i => if B (f (u i)) then f z else f (u i)
 refine ⟨g,?_,?_⟩
 · intro i; dsimp only [g]; split
   · rename_i b
     exact ⟨p z,fun t => ne i (h _ _ (one _ _ ⟨p _,b⟩ ⟨p _,t⟩))⟩
   exact ⟨p _,by assumption⟩
 intro i j e
 have back (a b) (eq : f (u a) = f (u b)) : a = b :=
   Fin.ext (congrArg (@Fin.val (n+1)) (h _ _ eq))
 dsimp only [g] at e
 split at e <;> split at e
 · exact back i j (one _ _ ⟨p _,by assumption⟩ ⟨p _,by assumption⟩)
 · exact False.elim (ne j (h _ _ e.symm))
 · exact False.elim (ne i (h _ _ e))
 exact back i j e
theorem display {n : Nat} {P : V → Prop} (s : Supply P n) (hn : 0 < n) :
 ∃ w : V → Fin n, ∀ i, ∃ x, P x ∧ w x = i := by
 obtain ⟨f,h,inj⟩ := s
 let g := fun x => if e : ∃ i, f i = x then Classical.choose e else ⟨0,hn⟩
 refine ⟨g,fun i => ⟨f i,h i,?_⟩⟩
 have e : ∃ j, f j = f i := ⟨i,rfl⟩
 dsimp only [g]; rw [dif_pos e]
 exact inj _ _ (Classical.choose_spec e)
def Unsafe (E : V → V → Prop) (S : V → Prop) (q : Nat) :=
 ∃ c : V → Fin q, Exterior E S c ∧ ¬ Fill E (fun x => ¬ S x) c
-- A closed walk with no immediate reversals on a bipartite graph
-- of length six is a six-cycle.
def NoHex (E : V → V → Prop) :=
 ∀ a b c d e f, E a b → E b c → E c d → E d e → E e f → E f a →
 a ≠ c → b ≠ d → c ≠ e → d ≠ f → e ≠ a → f ≠ b → False
variable {n : Nat}
theorem low (hn : 2 ≤ n) (sym : ∀ u v, E u v → E v u) (sq : SquareFree E)
 (L : V → Prop) (side : ∀ x y, E x y → (L x ↔ ¬ L y))
 (u : V) (su : S u) (deg : Supply (E u) (n+2))
 (one : Few (fun x => E u x ∧ S x)) : Unsafe E S (n+1) := by
 obtain ⟨w,h⟩ := display (discard deg S one) (by omega)
 obtain ⟨c,fix,pr⟩ := isolate (by omega) sym sq L side u w
 refine ⟨c,fun x y e a b => pr x y e (fun k => a (k.symm ▸ su)) (fun k => b (k.symm ▸ su)),?_⟩
 rintro ⟨g,gp,t⟩
 obtain ⟨x,⟨e,out⟩,v⟩ := h (g u)
 exact gp u x e (by rw [t x out,fix x e,v])
def Twin (E : V → V → Prop) (S : V → Prop) (u v : V) :=
 Few (fun x => E u x ∧ S x ∧ x ≠ v)
theorem spare (deg : Supply (E u) (n+2)) (small : Twin E S u v) :
 Supply (fun x => E u x ∧ ¬ S x) n := by
 have first := discard deg (fun x => x = v) (fun _ _ a b => a.2.trans b.2.symm)
 obtain ⟨g,h,k⟩ := discard first S (fun x y a b =>
    small x y ⟨a.1.1,a.2,a.1.2⟩ ⟨b.1.1,b.2,b.1.2⟩)
 exact ⟨g,fun i => ⟨(h i).1.1,(h i).2⟩,k⟩
open Expansion Girth
noncomputable def background (L : V → Prop) (q : Nat) (h : 2 ≤ q) (x : V) : Fin q :=
 if L x then ⟨0,by omega⟩ else ⟨1,by omega⟩
def Patch (E : V → V → Prop) (S : V → Prop) {q : Nat} (bg : V → Fin q) (u : V) :=
 ∃ c : V → Fin q, Exterior E S c ∧ (∀ x, ¬ ball E u 3 x → c x = bg x) ∧
 ∀ f, Proper E f → (∀ x, ¬ S x → ball E u 3 x → f x = c x) → False

theorem pairPatch (hn : 2 ≤ n) (sym : ∀ u v, E u v → E v u) (sq : SquareFree E)
 (six : NoHex E) (L : V → Prop) (side : ∀ x y, E x y → (L x ↔ ¬ L y))
 (u v : V) (su : S u) (sv : S v) (uv : E u v)
 (du : Supply (E u) (n+2)) (dv : Supply (E v) (n+2))
 (a : Twin E S u v) (b : Twin E S v u) : Patch E S (background L (n+1) (by omega)) u := by
 obtain ⟨f,hf⟩ := display (spare du a) (by omega)
 obtain ⟨g,hg⟩ := display (spare dv b) (by omega)
 let P := fun x => E u x ∨ E v x
 let D := fun x => ∃ z, ¬ S z ∧ P z ∧ E x z
 have out {x y} (h : ¬ S x) (k : S y) : x ≠ y := fun e => h (e.symm ▸ k)
 have path {x y z} (e : E x y) (k : E y z) : L x ↔ L z := by
   rw [side x y e,side y z k,not_not]
 have clash {x y} (e : E x y) (h : L x ↔ L y) : False := by
   have w := side x y e; exact iff_not_self (h.symm.trans w)
 have tri {x y z} (e : E x y) (r : E x z) (t : E y z) : False :=
   clash r (path e t)
 have first {x y} (hx : ¬ S x) (hy : ¬ S y) (e : E x y) (p : P x) (r : P y) : False := by
   rcases p with p|p <;> rcases r with r|r
   · exact tri p r e
   · exact out hy su (sq y u x v (sym _ _ e) (sym _ _ r) p uv (out hx sv))
   · exact out hy sv (sq y v x u (sym _ _ e) (sym _ _ r) p (sym _ _ uv) (out hx su))
   exact tri p r e
 have second {x y} (hx : ¬ S x) (hy : ¬ S y) (e : E x y) (p : D x) (r : D y) : False := by
   obtain ⟨z,nz,pz,xz⟩ := p
   obtain ⟨w,nw,pw,yw⟩ := r
   have zy : z ≠ y := by
     intro h; subst z; exact first hy nw yw pz pw
   have wx : w ≠ x := by
     intro h; subst w; exact first hx nz xz pw pz
   rcases pz with uz|vz <;> rcases pw with uw|vw
   · exact clash e ((path xz (sym _ _ uz)).trans (path uw (sym _ _ yw)))
   · exact six u z x y w v uz (sym _ _ xz) e yw (sym _ _ vw) (sym _ _ uv)
       (out hx su).symm zy wx.symm (out hy sv) (out nw su) (out nz sv).symm
   · exact six v z x y w u vz (sym _ _ xz) e yw (sym _ _ uw) uv
       (out hx sv).symm zy wx.symm (out hy su) (out nw sv) (out nz su).symm
   exact clash e ((path xz (sym _ _ vz)).trans (path vw (sym _ _ yw)))
 let top := Fin.last n
 let lift := fun i : Fin n => (⟨i.val,by omega⟩ : Fin (n+1))
 have ne (i) : lift i ≠ top := by intro h; have := congrArg Fin.val h; simp [lift,top] at this;omega
 let tag := fun x => if E u x then f x else g x
 let base := fun x => if L x then (⟨0,by omega⟩ : Fin n) else ⟨1,by omega⟩
 let c := fun x => if P x then lift (tag x) else if D x then top else lift (base x)
 have force {x y} (hx : ¬ S x) (hy : ¬ S y) (e : E x y) (px : P x) : c x ≠ c y := by
   have ny : ¬ P y := first hx hy e px
   have dy : D y := ⟨x,hx,px,sym _ _ e⟩
   dsimp only [c]; rw [if_pos px,if_neg ny,if_pos dy]; exact ne _
 have near (x) (px : P x) : ball E u 2 x := by
   rcases px with e|e
   · exact Or.inl (Or.inr ⟨u,rfl,e⟩)
   exact Or.inr ⟨v,Or.inr ⟨u,rfl,uv⟩,e⟩
 refine ⟨c,?_,?_,?_⟩
 · intro x y e hx hy
   by_cases px : P x
   · exact force hx hy e px
   by_cases py : P y
   · exact Ne.symm (force hy hx (sym _ _ e) py)
   dsimp only [c]; rw [if_neg px,if_neg py]
   split <;> split
   · exact False.elim (second hx hy e (by assumption) (by assumption))
   · exact Ne.symm (ne _)
   · exact ne _
   have cut := side x y e
   intro eq
   have d := congrArg Fin.val eq
   by_cases lx : L x
   · simp [lift,base,lx,cut.mp lx] at d
   have ly := (side y x (sym _ _ e)).mpr lx
   simp [lift,base,lx,ly] at d
 · intro x far
   have np : ¬ P x := fun p => far (.inl (near x p))
   have nd : ¬ D x := by
     rintro ⟨z,_,pz,e⟩
     exact far (.inr ⟨z,near z pz,sym _ _ e⟩)
   by_cases l : L x <;> simp [c,np,nd,base,lift,background,l]
 intro k pr h
 have only (z) (w : ∀ i, ∃ x, (E z x ∧ ¬ S x) ∧ tag x = i)
     (hit : ∀ x, E z x → P x) : k z = top := by
   by_cases low : (k z).val < n
   · let i : Fin n := ⟨(k z).val,low⟩
     obtain ⟨x,⟨e,nx⟩,t⟩ := w i
     apply False.elim; apply pr z x e
     rw [h x nx (.inl (near x (hit x e)))];dsimp only [c];rw [if_pos (hit x e),t]
   apply Fin.ext; simp [top];omega
 have ku := only u (by
   intro i; obtain ⟨x,⟨e,nx⟩,t⟩ := hf i
   exact ⟨x,⟨e,nx⟩,by simp [tag,e,t]⟩) (fun _ e => Or.inl e)
 have kv := only v (by
   intro i; obtain ⟨x,⟨e,nx⟩,t⟩ := hg i
   have bad : ¬ E u x := fun r => tri uv r e
   exact ⟨x,⟨e,nx⟩,by simp [tag,bad,t]⟩) (fun _ e => Or.inr e)
 exact pr _ _ uv (ku.trans kv.symm)
theorem pair (hn : 2 ≤ n) (sym : ∀ u v, E u v → E v u) (sq : SquareFree E)
 (six : NoHex E) (L : V → Prop) (side : ∀ x y, E x y → (L x ↔ ¬ L y))
 (u v : V) (su : S u) (sv : S v) (uv : E u v)
 (du : Supply (E u) (n+2)) (dv : Supply (E v) (n+2))
 (a : Twin E S u v) (b : Twin E S v u) : Unsafe E S (n+1) := by
 obtain ⟨c,ok,_,stop⟩ := pairPatch hn sym sq six L side u v su sv uv du dv a b
 refine ⟨c,ok,?_⟩
 rintro ⟨k,pr,h⟩
 exact stop k pr (fun x out _ => h x out)
#print axioms low
#print axioms pair
end Obstacle
