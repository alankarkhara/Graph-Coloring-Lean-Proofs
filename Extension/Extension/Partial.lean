import Audit
open Classical
namespace Partial
variable {V : Type} {q : Nat}
-- A partial assignment is supported on P. The injection on P certifies its size.
structure Small (P : V → Prop) (index : V → Fin q) : Prop where
 inj : ∀ x y, P x → P y → index x = index y → x = y
variable {P : V → Prop} {idx : V → Fin q}
theorem unique (size : Small P idx) (c : V → Fin q)
 (sur : ∀ a, ∃ x, P x ∧ c x = a) :
 ∀ x y, P x → P y → c x = c y → x = y := by
 let f := fun a => Classical.choose (sur a)
 have spec (a) : P (f a) ∧ c (f a) = a := Classical.choose_spec (sur a)
 have onto := Audit.onto q (fun a => idx (f a)) (by
   intro a b eq
   have e := size.inj _ _ (spec a).1 (spec b).1 eq
   exact (spec a).2.symm.trans ((congrArg c e).trans (spec b).2))
 have back (x) (hx : P x) : f (c x) = x := by
   obtain ⟨a,h⟩ := onto (idx x)
   have e := size.inj _ _ (spec a).1 hx h
   rw [← e,(spec a).2]
 intro x y hx hy e
 exact (back x hx).symm.trans ((congrArg f e).trans (back y hy))
def Fill (E : V → V → Prop) (Q : V → Prop) (c : V → Fin q) :=
 ∃ f : V → Fin q, (∀ u v, E u v → f u ≠ f v) ∧ (∀ u, Q u → f u = c u)
def SquareFree (E : V → V → Prop) :=
 ∀ u v x y, E u x → E u y → E v x → E v y → x ≠ y → u = v
def Block (E : V → V → Prop) (Q : V → Prop) (c : V → Fin q) :=
 ∃ u, ∀ a, ∃ x, Q x ∧ E u x ∧ c x = a
variable {E : V → V → Prop} {c : V → Fin q}
theorem oneSide (hq : 3 ≤ q) (size : Small P idx)
 (sym : ∀ u v, E u v → E v u) (sq : SquareFree E)
 (L : V → Prop) (side : ∀ u v, E u v → (L u ↔ ¬ L v))
 (onL : ∀ u, P u → L u) (sur : ∀ a, ∃ x, P x ∧ c x = a)
 (safe : ¬ Block E P c) : Fill E P c := by
 let a : Fin q := ⟨0,by omega⟩
 let b : Fin q := ⟨1,by omega⟩
 let d : Fin q := ⟨2,by omega⟩
 have ba : b ≠ a := by intro e; have := congrArg Fin.val e; simp [a,b,d] at this
 have da : d ≠ a := by intro e; have := congrArg Fin.val e; simp [a,b,d] at this
 have db : d ≠ b := by intro e; have := congrArg Fin.val e; simp [a,b,d] at this
 let sees := fun u i => ∃ x, P x ∧ E u x ∧ c x = i
 let full := fun u => ∀ i, i ≠ a → sees u i
 let g := fun x => if P x then c x else if ∃ u, E u x ∧ full u then b else a
 have fromP (u i) (ia : i ≠ a) (ib : i ≠ b) (x) (e : E u x) (h : g x = i) : sees u i := by
   dsimp only [g] at h
   split at h
   · exact ⟨x,by assumption,e,h⟩
   split at h
   · exact False.elim (ib h.symm)
   · exact False.elim (ia h.symm)
 have spare (u) : ∃ i, ∀ x, E u x → g x ≠ i := by
   apply Classical.byContradiction
   intro bad
   have all (i) : ∃ x, E u x ∧ g x = i := by
     apply Classical.byContradiction
     intro no
     exact bad ⟨i,fun x e h => no ⟨x,e,h⟩⟩
   have fu : full u := by
     intro i ia
     obtain ⟨x,e,h⟩ := all i
     by_cases px : P x
     · exact ⟨x,px,e,by simpa [g,px] using h⟩
     obtain ⟨w,wx,fw⟩ : ∃ w, E w x ∧ full w := by
       apply Classical.byContradiction; intro hn
       exact ia (by simpa [g,px,hn] using h.symm)
     obtain ⟨y,uy,gy⟩ := all d
     obtain ⟨z,pz,uz,cz⟩ := fromP u d da db y uy gy
     obtain ⟨t,pt,wt,ct⟩ := fw d da
     have eq := unique size c sur t z pt pz (ct.trans cz.symm)
     subst t
     have wu := sq w u x z wx wt e uz (fun e => px (e.symm ▸ pz))
     exact wu ▸ fw i ia
   apply safe
   refine ⟨u,?_⟩
   intro i
   by_cases ia : i = a
   · subst i
     obtain ⟨x,e,h⟩ := all a
     by_cases px : P x
     · exact ⟨x,px,e,by simpa [g,px] using h⟩
     have ex : ∃ w, E w x ∧ full w := ⟨u,e,fu⟩
     exact False.elim (ba (by simpa [g,px,ex] using h))
   exact fu i ia
 let f := fun x => if L x then g x else Classical.choose (spare x)
 have cross (u v) (e : E u v) (hu : L u) (hv : ¬ L v) : f u ≠ f v := by
   simpa [f,hu,hv] using Classical.choose_spec (spare v) u (sym u v e)
 refine ⟨f,?_,fun u h => by simp [f,onL u h,g,h]⟩
 intro u v e
 by_cases hu : L u
 · exact cross u v e hu ((side u v e).mp hu)
 exact Ne.symm (cross v u (sym u v e) ((side v u (sym u v e)).mpr hu) hu)
theorem defaults (L : V → Prop) (side : ∀ u v, E u v → (L u ↔ ¬ L v))
 (ok : ∀ u v, E u v → P u → P v → c u ≠ c v)
 (a b : Fin q) (ne : a ≠ b)
 (ha : ∀ x, P x → ¬ L x → c x ≠ a)
 (hb : ∀ x, P x → L x → c x ≠ b) : Fill E P c := by
 refine ⟨fun x => if P x then c x else if L x then a else b,?_,by intro x h; simp [h]⟩
 intro u v e
 by_cases pu : P u <;> by_cases pv : P v <;> by_cases lu : L u
 all_goals first
  | have lv := (side u v e).mp lu
  | have lv := Classical.byContradiction (fun n : ¬ L v => lu ((side u v e).mpr n))
 all_goals simp only [pu,pv,lu,lv,if_true,if_false,not_false_eq_true] <;>
   first | exact ok u v e pu pv | exact ha u pu lu | exact hb u pu lu
         | exact Ne.symm (ha v pv lv) | exact Ne.symm (hb v pv lv) | exact ne | exact Ne.symm ne
theorem extension (hq : 3 ≤ q) (size : Small P idx)
 (sym : ∀ u v, E u v → E v u) (sq : SquareFree E)
 (L : V → Prop) (side : ∀ u v, E u v → (L u ↔ ¬ L v))
 (ok : ∀ u v, E u v → P u → P v → c u ≠ c v) :
 Fill E P c ↔ ¬ Block E P c := by
 constructor
 · rintro ⟨f,pr,h⟩ ⟨u,all⟩
   obtain ⟨v,p,e,t⟩ := all (f u)
   exact pr u v e ((h v p).trans t).symm
 intro safe
 by_cases sur : ∀ a, ∃ x, P x ∧ c x = a
 · by_cases left : ∀ x, P x → L x
   · exact oneSide hq size sym sq L side left sur safe
   by_cases right : ∀ x, P x → ¬ L x
   · exact oneSide hq size sym sq (fun x => ¬ L x) (fun u v e => not_congr (side u v e)) right sur safe
   obtain ⟨x,px,lx⟩ : ∃ x, P x ∧ L x := by
     apply Classical.byContradiction; intro h; exact right (fun x p l => h ⟨x,p,l⟩)
   obtain ⟨y,py,ly⟩ : ∃ y, P y ∧ ¬ L y := by
     apply Classical.byContradiction; intro h
     exact left (fun y p => Classical.byContradiction fun n => h ⟨y,p,n⟩)
   have un := unique size c sur
   exact defaults L side ok (c x) (c y) (fun e => ly (un x y px py e ▸ lx))
    (fun z p n e => n ((un z x p px e).symm ▸ lx))
    (fun z p l e => ly (un z y p py e ▸ l))
 obtain ⟨a,miss⟩ : ∃ a, ∀ x, P x → c x ≠ a := by
   apply Classical.byContradiction; intro h; apply sur; intro i
   apply Classical.byContradiction; intro no; exact h ⟨i,fun x p e => no ⟨x,p,e⟩⟩
 by_cases dl : ∃ b, b ≠ a ∧ ∀ x, P x → L x → c x ≠ b
 · obtain ⟨b,ba,h⟩ := dl
   exact defaults L side ok a b ba.symm (fun x p _ => miss x p) h
 by_cases dr : ∃ b, b ≠ a ∧ ∀ x, P x → ¬ L x → c x ≠ b
 · obtain ⟨b,ba,h⟩ := dr
   exact defaults L side ok b a ba h (fun x p _ => miss x p)
 have right (b) (ba : b ≠ a) : ∃ x, P x ∧ ¬ L x ∧ c x = b := by
   apply Classical.byContradiction; intro h
   exact dr ⟨b,ba,fun x p l e => h ⟨x,p,l,e⟩⟩
 let b : Fin q := ⟨(a.val+1)%q, Nat.mod_lt _ (by omega)⟩
 let d : Fin q := ⟨(a.val+2)%q, Nat.mod_lt _ (by omega)⟩
 have diff (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 2) :
     (a.val+i)%q = if a.val+i < q then a.val+i else a.val+i-q := by
   split
   · exact Nat.mod_eq_of_lt (by omega)
   rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
 have ba : b ≠ a := by
   intro e; have h := congrArg Fin.val e; dsimp [b] at h; rw [diff 1 (by decide) (by decide)] at h; split at h <;> omega
 have da : d ≠ a := by
   intro e; have h := congrArg Fin.val e; dsimp [d] at h; rw [diff 2 (by decide) (by decide)] at h; split at h <;> omega
 have bd : b ≠ d := by
   intro e; have h := congrArg Fin.val e; dsimp [b,d] at h
   rw [diff 1 (by decide) (by decide),diff 2 (by decide) (by decide)] at h
   split at h <;> split at h <;> omega
 obtain ⟨x,px,lx,cx⟩ := right b ba
 obtain ⟨y,py,ly,cy⟩ := right d da
 let t := fun z => if L z then c z else a
 have ts : ∀ i, ∃ z, P z ∧ t z = i := by
   intro i; by_cases ia : i = a
   · exact ⟨x,px,by simp [t,lx,ia]⟩
   apply Classical.byContradiction; intro h
   exact dl ⟨i,ia,fun z p l e => h ⟨z,p,by simp [t,l,e]⟩⟩
 have eq := unique size t ts x y px py (by simp [t,lx,ly])
 exact False.elim (bd (cx.symm.trans ((congrArg c eq).trans cy)))
#print axioms extension
end Partial
