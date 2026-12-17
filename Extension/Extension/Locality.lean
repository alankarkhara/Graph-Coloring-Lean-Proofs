import Partial
open Classical Partial
namespace Locality
variable {V I : Type} {q : Nat} {E : V → V → Prop} {S : V → Prop}
def Rainbow (A : V → Prop) (c : V → Fin q) := ∀ a, ∃ x, A x ∧ c x = a
def Exterior (E : V → V → Prop) (S : V → Prop) (c : V → Fin q) :=
 ∀ u v, E u v → ¬ S u → ¬ S v → c u ≠ c v
def Represents (E : V → V → Prop) (S : V → Prop) (A : I → V → Prop)
 (T : I → (V → Fin q) → Prop) :=
 (∀ i x, A i x → ¬ S x) ∧ (∀ i, ∃ idx : V → Fin q, Small (A i) idx) ∧
 (∀ i x y, (∀ v, A i v → x v = y v) → T i x → T i y) ∧
 ∀ c, Exterior E S c → (Fill E (fun v => ¬ S v) c ↔ ∀ i, T i c)
-- Local hyperedges, with unused indices allowed. A rainbow witness and
-- an injection into the palette force exactly q vertices per used scope.
def Used (A : I → V → Prop) (q : Nat) (E : V → V → Prop) (S : V → Prop) (i : I) (v : V) :=
 S v ∧ (∀ x, A i x → E v x) ∧ ∃ w : V → Fin q, Rainbow (A i) w
def Cover (A : I → V → Prop) (q : Nat) (E : V → V → Prop) (S : V → Prop) :=
 (∀ i, ∃ idx : V → Fin q, Small (A i) idx) ∧
 ∀ v, S v → ∀ w : V → Fin q, Rainbow (E v) w →
    ∃ i, Used A q E S i v ∧ Rainbow (A i) w
theorem exclusive (hq : 3 ≤ q) (sq : SquareFree E) {A : I → V → Prop} {i : I} {v u : V}
 (a : Used A q E S i v) (b : Used A q E S i u) : v = u := by
 obtain ⟨c,h⟩ := a.2.2
 obtain ⟨x,hx,cx⟩ := h ⟨0,by omega⟩
 obtain ⟨y,hy,cy⟩ := h ⟨1,by omega⟩
 apply sq v u x y (a.2.1 x hx) (a.2.1 y hy) (b.2.1 x hx) (b.2.1 y hy)
 intro e; subst y
 have eq := congrArg Fin.val (cx.symm.trans cy); contradiction

theorem isolate (hq : 3 ≤ q) (sym : ∀ u v, E u v → E v u) (sq : SquareFree E)
 (L : V → Prop) (side : ∀ u v, E u v → (L u ↔ ¬ L v))
 (v : V) (w : V → Fin q) :
 ∃ c : V → Fin q, (∀ x, E v x → c x = w x) ∧
   ∀ x y, E x y → x ≠ v → y ≠ v → c x ≠ c y := by
 let Opp := fun x => ¬ (L v ↔ L x)
 have across (x y) (e : E x y) : Opp x ↔ ¬ Opp y := by
   dsimp only [Opp]; rw [side x y e]; by_cases lv : L v <;> by_cases ly : L y <;> simp [lv,ly]
 have self : ¬ Opp v := by simp [Opp]
 let a : Fin q := ⟨0,by omega⟩
 let b : Fin q := ⟨1,by omega⟩
 let d : Fin q := ⟨2,by omega⟩
 let f := fun x => if E v x then w x else a
 let g := fun y => if ∃ x, E y x ∧ f x = b then d else b
 have diff (x y) (e : E x y) (yv : y ≠ v) : f x ≠ g y := by
   intro eq
   have yx := sym x y e
   dsimp only [g] at eq
   split at eq
   · rename_i h
     obtain ⟨z,yz,hz⟩ := h
     have vx : E v x := by
       apply Classical.byContradiction; intro n
       simp [f,n,a,d] at eq
     have vz : E v z := by
       apply Classical.byContradiction; intro n
       simp [f,n,a,b] at hz
     have xz : x ≠ z := by
       intro k; subst z; have := congrArg Fin.val (hz.symm.trans eq); simp [b,d] at this
     exact yv (sq y v x z yx yz vx vz xz)
   · rename_i h
     exact h ⟨x,yx,eq⟩
 refine ⟨fun x => if Opp x then f x else g x,?_,?_⟩
 · intro x e; have ox := (across x v (sym v x e)).mpr self
   dsimp only; rw [if_pos ox]; simp [f,e]
 intro x y e xv yv
 by_cases ox : Opp x
 · dsimp only; rw [if_pos ox,if_neg ((across x y e).mp ox)]; exact diff x y e yv
 have oy := (across y x (sym x y e)).mpr ox
 dsimp only; rw [if_neg ox,if_pos oy]; exact Ne.symm (diff y x (sym x y e) xv)

theorem reduction (hq : 3 ≤ q) (sym : ∀ u v, E u v → E v u) (sq : SquareFree E)
 (L : V → Prop) (side : ∀ u v, E u v → (L u ↔ ¬ L v))
 (ind : ∀ u v, E u v → S u → ¬ S v) (A : I → V → Prop)
 (ext : ∀ i x, A i x → ¬ S x) :
 (∃ T : I → (V → Fin q) → Prop, Represents E S A T) ↔ Cover A q E S := by
 constructor
 · rintro ⟨T,_,sizes,locality,sound⟩
   refine ⟨sizes,?_⟩
   intro v sv w rainbow
   obtain ⟨c,agree,pr⟩ := isolate hq sym sq L side v w
   have out : Exterior E S c :=
     fun x y e hx hy => pr x y e (fun eq => hx (eq.symm ▸ sv)) (fun eq => hy (eq.symm ▸ sv))
   have fail : ¬ Fill E (fun x => ¬ S x) c := by
     rintro ⟨f,p,h⟩
     obtain ⟨x,e,wx⟩ := rainbow (f v)
     exact p v x e (by rw [h x (ind _ _ e sv),agree x e,wx])
   obtain ⟨i,no⟩ : ∃ i, ¬ T i c := by
     apply Classical.byContradiction; intro h
     exact fail ((sound c out).mpr (fun i => Classical.byContradiction fun n => h ⟨i,n⟩))
   have impossible : ¬ Fill E (A i) c := by
     rintro ⟨f,p,h⟩
     have ofull : Exterior E S f := fun x y e _ _ => p x y e
     have pass := (sound f ofull).mp ⟨f,p,fun _ _ => rfl⟩ i
     exact no (locality i f c h pass)
   obtain ⟨idx,sm⟩ := sizes i
   have legal : ∀ x y, E x y → A i x → A i y → c x ≠ c y :=
     fun x y e hx hy => out x y e (ext i x hx) (ext i y hy)
   obtain ⟨u,hu⟩ : Block E (A i) c :=
     Classical.byContradiction (fun n => impossible ((extension hq sm sym sq L side legal).mpr n))
   have uv : u = v := by
     apply Classical.byContradiction; intro ne
     obtain ⟨x,hx,e,cx⟩ := hu (c u)
     exact pr u x e ne (fun h => ext i x hx (h.symm ▸ sv)) cx.symm
   subst u
   have all : Rainbow (A i) c := by
     intro a; obtain ⟨x,hx,_,e⟩ := hu a; exact ⟨x,hx,e⟩
   have near (x) (hx : A i x) : E v x := by
     obtain ⟨y,hy,e,cy⟩ := hu (c x)
     exact unique sm c all y x hy hx cy ▸ e
   refine ⟨i,⟨sv,near,c,all⟩,?_⟩
   intro a
   obtain ⟨x,hx,e,cx⟩ := hu a
   exact ⟨x,hx,(agree x e).symm.trans cx⟩
 · rintro ⟨sizes,tight⟩
   refine ⟨fun i c => (∃ v, Used A q E S i v) → ¬ Rainbow (A i) c,ext,sizes,?_,?_⟩
   · intro i x y eq pass use ry
     apply pass use
     intro a; obtain ⟨v,h,e⟩ := ry a; exact ⟨v,h,(eq v h).trans e⟩
   intro c out
   constructor
   · rintro ⟨f,p,h⟩ i ⟨v,_,near,_⟩ all
     obtain ⟨x,hx,e⟩ := all (f v)
     exact p v x (near x hx) ((h x (ext i x hx)).trans e).symm
   intro checks
   have spare (v) (sv : S v) : ∃ a, ∀ x, E v x → c x ≠ a := by
     apply Classical.byContradiction; intro n
     have all : Rainbow (E v) c := by
       intro a; apply Classical.byContradiction; intro no
       exact n ⟨a,fun x e h => no ⟨x,e,h⟩⟩
     obtain ⟨i,u,w⟩ := tight v sv c all
     exact checks i ⟨v,u⟩ w
   let f := fun x => if h : S x then Classical.choose (spare x h) else c x
   refine ⟨f,?_,by intro x h; simp [f,h]⟩
   intro x y e
   by_cases hx : S x
   · have hy := ind x y e hx
     simpa [f,hx,hy] using Ne.symm (Classical.choose_spec (spare x hx) y e)
   by_cases hy : S y
   · simpa [f,hx,hy] using Classical.choose_spec (spare y hy) x (sym x y e)
   simpa [f,hx,hy] using out x y e hx hy
#print axioms exclusive
#print axioms reduction
-- Compare cardinalities by injections. Total local cost uses a dependent sum.
def Fits (X Y : Type) := ∃ f : X → Y, ∀ x y, f x = f y → x = y
def Tight (v : V) (q : Nat) (E : V → V → Prop) (A : I → V → Prop) :=
 (∀ i, (∀ x, A i x → E v x) ∧ (∃ idx : V → Fin q, Small (A i) idx) ∧
    ∃ w : V → Fin q, Rainbow (A i) w) ∧
 ∀ w : V → Fin q, Rainbow (E v) w → ∃ i, Rainbow (A i) w
def Optimal (v : V) (q : Nat) (E : V → V → Prop) (X : Type) :=
 (∃ H : X → V → Prop, Tight v q E H) ∧
 (∀ (Y : Type) (H : Y → V → Prop), Tight v q E H → Fits X Y)
theorem additive (hq : 3 ≤ q) (sym : ∀ u v, E u v → E v u) (sq : SquareFree E)
 (L : V → Prop) (side : ∀ u v, E u v → (L u ↔ ¬ L v))
 (ind : ∀ u v, E u v → S u → ¬ S v)
 (X : Subtype S → Type) (opt : ∀ v, Optimal v.val q E (X v)) :
 (∃ (A : Sigma X → V → Prop) (T : Sigma X → (V → Fin q) → Prop), Represents E S A T) ∧
 (∀ (J : Type) (A : J → V → Prop) (T : J → (V → Fin q) → Prop),
   Represents E S A T → Fits (Sigma X) J) := by
 constructor
 · let H := fun v => Classical.choose (opt v).1
   have h (v : Subtype S) : Tight v.val q E (H v) := Classical.choose_spec (opt v).1
   let A := fun i : Sigma X => H i.fst i.snd
   have ext (i : Sigma X) (x) (hx : A i x) := ind _ _ (((h i.fst).1 i.snd).1 x hx)
   refine ⟨A,(reduction hq sym sq L side ind A ?_).mpr ?_⟩
   · exact fun i x hx => ext i x hx i.fst.property
   refine ⟨fun i => ((h i.fst).1 i.snd).2.1,?_⟩
   intro v sv w all
   obtain ⟨j,r⟩ := (h ⟨v,sv⟩).2 w all
   exact ⟨⟨⟨v,sv⟩,j⟩,⟨sv,((h ⟨v,sv⟩).1 j).1,w,r⟩,r⟩
 intro J A T rep
 obtain ⟨sm,cover⟩ := (reduction hq sym sq L side ind A rep.1).mp ⟨T,rep⟩
 let Y := fun v : Subtype S => {j : J // Used A q E S j v.val}
 have fit (v) : Fits (X v) (Y v) := by
   apply (opt v).2 (Y v) (fun j => A j.val)
   refine ⟨fun i => ⟨i.property.2.1,sm i.val,i.property.2.2⟩,?_⟩
   intro w all
   obtain ⟨j,u,r⟩ := cover v.val v.property w all
   exact ⟨⟨j,u⟩,r⟩
 let g := fun v => Classical.choose (fit v)
 refine ⟨fun i => (g i.fst i.snd).val,?_⟩
 rintro ⟨v,x⟩ ⟨u,y⟩ eq
 change (g v x).val = (g u y).val at eq
 have ev : v = u := by
   have a := (g v x).property
   rw [eq] at a
   exact Subtype.ext (exclusive hq sq a (g u y).property)
 subst u
 have xy := Classical.choose_spec (fit v) x y (Subtype.ext eq)
 rw [xy]
#print axioms additive
end Locality
