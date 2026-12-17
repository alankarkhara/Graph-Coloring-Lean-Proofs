import Audit
open Classical
namespace Girth
variable {V : Type} {E : V → V → Prop} {g q : Nat} {L : List V}
-- Connected order, root last. Every addition has an earlier neighbor.
inductive Growth (E : V → V → Prop) : List V → Prop where
 | root (v) : Growth E [v]
 | add {x y L} : Growth E L → x ∉ L → y ∈ L → E x y → Growth E (x::L)
-- Short-cycle exclusion in connected-order form.
def High (E : V → V → Prop) (g : Nat) :=
 ∀ {L}, Growth E L → L.length + 1 < g → ∀ {x y z}, x ∉ L →
 y ∈ L → z ∈ L → E x y → E x z → y = z
def Rim (E : V → V → Prop) (L : List V) (x : V) :=
 x ∉ L ∧ ∃ y, y ∈ L ∧ E x y
def Far (E : V → V → Prop) (L : List V) (x : V) :=
 x ∉ L ∧ ¬ Rim E L x
theorem independent (h : High E g) (t : Growth E L) (n : L.length + 2 < g)
 {x y} (a : Rim E L x) (b : Rim E L y) (xy : E x y) (ne : x ≠ y) : False := by
 obtain ⟨u,hu,e⟩ := a.2
 obtain ⟨v,hv,d⟩ := b.2
 have k := h (.add t b.1 hv d) (by simp; omega) (x:=x)
   (by simp [ne,a.1]) (List.mem_cons_of_mem y hu) (List.mem_cons_self ..) e xy
 exact b.1 (k ▸ hu)
theorem uniqueContact (h : High E g) (t : Growth E L) (n : L.length + 3 < g)
 (sym : ∀ x y, E x y → E y x) {x y z} (a : Far E L x)
 (b : Rim E L y) (c : Rim E L z) (xy : E x y) (xz : E x z) : y = z := by
 apply byContradiction
 intro ne
 obtain ⟨u,hu,e⟩ := b.2
 obtain ⟨v,hv,d⟩ := c.2
 have zx : z ≠ x := fun eq => a.2 (eq ▸ c)
 have nx : x ∉ y::L := by simp [show x ≠ y from fun eq => a.2 (eq.symm ▸ b),a.1]
 have k := h (.add (.add t b.1 hu e) nx (List.mem_cons_self ..) xy)
   (by simp; omega) (x:=z) (by simp [zx,Ne.symm ne,c.1])
   (List.mem_cons_of_mem x (List.mem_cons_of_mem y hv)) (List.mem_cons_self ..) d (sym _ _ xz)
 exact a.1 (k ▸ hv)
def Proper (E : V → V → Prop) (f : V → Fin q) := ∀ x y, E x y → f x ≠ f y
def Stops (E : V → V → Prop) (L : List V) (c : V → Fin q) :=
 ∀ f : V → Fin q, (∀ x y, x ∈ L → E x y → f x ≠ f y) → (∀ x, Rim E L x → f x = c x) → False
theorem labels (h : High E g) (sym : ∀ x y, E x y → E y x)
 (loop : ∀ x, ¬ E x x) (reg : ∀ x, ∃ p : V → Fin q, ∀ a, ∃ y, E x y ∧ p y = a)
 (t : Growth E L) (n : L.length + 1 < g) : ∃ c : V → Fin q, Stops E L c := by
 induction t with
 | root x =>
   obtain ⟨p,hp⟩ := reg x
   refine ⟨p,?_⟩
   intro f ok fix
   obtain ⟨y,e,k⟩ := hp (f x)
   exact ok x y (by simp) e ((fix y ⟨by simp; intro eq; subst y; exact loop x e,
     x,by simp,sym _ _ e⟩).trans k).symm
 | @add x y L t nx hy e ih =>
   simp only [List.length_cons] at n
   obtain ⟨c,hc⟩ := ih (by omega)
   obtain ⟨p,hp⟩ := reg x
   let s := Audit.swap (p y) (c x)
   let d := fun z => if E x z then s (p z) else c z
   refine ⟨d,?_⟩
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

theorem bound (t : Growth E L) (S : List V) (sub : L ⊆ S) : L.length ≤ S.length := by
 induction t generalizing S with
 | root x =>
   cases S with
   | nil => have k := sub (List.mem_singleton_self x); simp at k
   | cons => simp
 | @add x _ L _ nx _ _ ih =>
   have hx : x ∈ S := sub (List.mem_cons_self ..)
   have k := ih (S.erase x) (by
     intro z hz
     have ne : z ≠ x := fun eq => nx (eq ▸ hz)
     exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hz)))
   rw [List.length_erase_of_mem hx] at k
   have pos : S.length > 0 := by cases S <;> simp_all
   simp only [List.length_cons]; omega

theorem component {L : List V} (S : List V) (t : Growth E L) (sub : L ⊆ S) :
 ∃ T, Growth E T ∧ T ⊆ S ∧ ∀ x, Rim E T x → x ∉ S := by
 by_cases done : ∀ x, Rim E L x → x ∉ S
 · exact ⟨L,t,sub,done⟩
 simp only [not_forall,not_imp,not_not] at done
 obtain ⟨x,⟨nx,y,hy,e⟩,hx⟩ := done
 have a : x::L ⊆ S := by
   intro z hz
   rcases List.mem_cons.mp hz with rfl|k
   · exact hx
   · exact sub k
 have _b := bound (.add t nx hy e) S a
 exact component S (.add t nx hy e) a
termination_by S.length - L.length
decreasing_by simp only [List.length_cons] at *; omega

def Outside (E : V → V → Prop) (S : List V) (c : V → Fin q) :=
 ∀ x y, x ∉ S → y ∉ S → E x y → c x ≠ c y

-- The remaining exterior lemma is explicit. At a singleton the stopping
-- condition matters because the boundary cannot be colored arbitrarily.
def Realization (E : V → V → Prop) (g q : Nat) :=
 ∀ {T}, Growth E T → T.length + 3 < g → ∀ c : V → Fin q, Stops E T c →
 ∃ d : V → Fin q, Outside E T d ∧ ∀ x, Rim E T x → d x = c x

theorem reduction (h : High E g) (sym : ∀ x y, E x y → E y x)
 (loop : ∀ x, ¬ E x x) (reg : ∀ x, ∃ p : V → Fin q, ∀ a, ∃ y, E x y ∧ p y = a)
 (realize : Realization E g q) (S : List V) (ne : ∃ x, x ∈ S) (n : S.length + 3 < g) :
 ∃ d : V → Fin q, Outside E S d ∧ ¬ ∃ f, Proper E f ∧ ∀ x, x ∉ S → f x = d x := by
 obtain ⟨x,hx⟩ := ne
 obtain ⟨T,t,sub,cut⟩ := component S (Growth.root (E:=E) x) (by
   intro y hy; simp at hy; exact hy.symm ▸ hx)
 have b := bound t S sub
 obtain ⟨c,stop⟩ := labels h sym loop reg t (by omega)
 obtain ⟨d,ok,fix⟩ := realize t (by omega) c stop
 refine ⟨d,fun u v a b => ok u v (fun k => a (sub k)) (fun k => b (sub k)),?_⟩
 rintro ⟨f,p,w⟩
 exact stop f (fun u v _ => p u v) (fun u r => (w u (cut u r)).trans (fix u r))

def Allowed (E : V → V → Prop) (T : List V) (c : V → Fin q) (x : V) (i : Fin q) :=
 ∀ y, Rim E T y → E x y → i ≠ c y

theorem oneMissing (h : High E g) (sym : ∀ x y, E x y → E y x)
 (t : Growth E L) (n : L.length + 3 < g) (c : V → Fin q)
 {x} (a : Far E L x) {i j} (bi : ¬ Allowed E L c x i) (bj : ¬ Allowed E L c x j) :
 i = j := by
 simp only [Allowed,not_forall,not_imp,ne_eq,not_not] at bi bj
 obtain ⟨y,b,e,rfl⟩ := bi
 obtain ⟨z,d,k,rfl⟩ := bj
 exact congrArg c (uniqueContact h t n sym a b d e k)

def Lists (E : V → V → Prop) (T : List V) (c : V → Fin q) :=
 ∃ f : V → Fin q, (∀ x, Far E T x → Allowed E T c x (f x)) ∧
   ∀ x y, Far E T x → Far E T y → E x y → f x ≠ f y

theorem glue (h : High E g) (sym : ∀ x y, E x y → E y x) (loop : ∀ x, ¬ E x x)
 (t : Growth E L) (n : L.length + 3 < g) (c : V → Fin q) :
 Lists E L c ↔ ∃ d : V → Fin q, Outside E L d ∧ ∀ x, Rim E L x → d x = c x := by
 constructor
 · rintro ⟨f,a,b⟩
   refine ⟨fun x => if Rim E L x then c x else f x,?_,fun _ r => if_pos r⟩
   intro x y nx ny e
   dsimp only
   split <;> split
   · rename_i rx ry
     exact False.elim (independent h t (by omega) rx ry e (by intro eq; subst y; exact loop x e))
   · rename_i rx ry
     exact Ne.symm (a y ⟨ny,ry⟩ x rx (sym _ _ e))
   · rename_i rx ry
     exact a x ⟨nx,rx⟩ y ry e
   · rename_i rx ry
     exact b x y ⟨nx,rx⟩ ⟨ny,ry⟩ e
 · rintro ⟨d,ok,fix⟩
   refine ⟨d,?_,fun x y a b => ok x y a.1 b.1⟩
   intro x a y b e
   rw [← fix y b]
   exact ok x y a.1 b.1 e

theorem singleton (sym : ∀ x y, E x y → E y x) (loop : ∀ x, ¬ E x x)
 (x : V) (c : V → Fin q) :
 Stops E [x] c ↔ ∀ i, ∃ y, E x y ∧ c y = i := by
 constructor
 · intro stop i
   apply byContradiction
   intro bad
   apply stop (fun z => if z = x then i else c z)
   · intro u v hu e
     simp only [List.mem_singleton] at hu
     subst u
     have ne : v ≠ x := by intro eq; subst v; exact loop x e
     simp only [if_pos rfl,if_neg ne]
     exact fun eq => bad ⟨v,e,eq.symm⟩
   · intro z r
     exact if_neg (fun eq => r.1 (by simp [eq]))
 · intro all f ok fix
   obtain ⟨y,e,k⟩ := all (f x)
   exact ok x y (by simp) e ((fix y ⟨by simp; intro eq; subst y; exact loop x e,
     x,by simp,sym _ _ e⟩).trans k).symm
end Girth
