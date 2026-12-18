import Recover
namespace Two
variable {V E Q : Type} (g : Data V E Q)
inductive Chain (E : Type)
  | nil
  | edge (e : E)
  | plus (x y : Chain E)
  | minus (x y : Chain E)
def pair (w : E → Int) : Chain E → Int
  | .nil => 0
  | .edge e => w e
  | .plus x y => pair w x + pair w y
  | .minus x y => pair w x - pair w y
def face (q : Q) : Chain E :=
  let a := fun i => if g.rev q i then Chain.minus .nil (.edge (g.arc q i)) else .edge (g.arc q i)
  .plus (.plus (.plus (.plus (a 0) (a 1)) (a 2)) (a 3)) (a 4)
def boundaryZero (x : Chain E) := ∀ c : V → Int, pair (fun e => c (g.dst e)-c (g.src e)) x %3=0
inductive generated : Chain E → Prop
  | pent (q : Q) : generated (face g q)
  | zero : generated .nil
  | add {x y} : generated x → generated y → generated (.plus x y)
  | sub {x y} : generated x → generated y → generated (.minus x y)
  | equiv {x y} : generated x → (∀ w, (pair w x-pair w y)%3=0) → generated y
def primal := ∀ x, boundaryZero g x → generated g x
theorem faceValue (s : E → Bool) (q : Q) (h : loop (oriented g s q)) :
    pair (fun e => sign (s e)) (face g q)%3=0 := by
  have eq (i : Pos) :
      pair (fun e => sign (s e)) (if g.rev q i then Chain.minus .nil (.edge (g.arc q i))
        else .edge (g.arc q i)) = sign (oriented g s q i) := by
    unfold oriented
    cases g.rev q i <;> cases he : s (g.arc q i) <;> simp [pair,he,sign]
  simp only [face,pair,eq]
  exact h
theorem annihilate (s : E → Bool) (h : ∀ q, loop (oriented g s q)) (x) (hx : generated g x) :
    pair (fun e => sign (s e)) x%3=0 := by
  induction hx with
  | pent q => exact faceValue g s q (h q)
  | zero => rfl
  | add _ _ ih ik => rw [pair]; omega
  | sub _ _ ih ik => rw [pair]; omega
  | equiv _ he ih => have := he (fun e => sign (s e)); omega
variable [DecidableEq V]
abbrev Forest (V E : Type) := V → V × Chain E
def link (z : Forest V E) (e : E) : Forest V E :=
  let a := z (g.src e)
  let b := z (g.dst e)
  let shift := Chain.minus (.plus a.2 (.edge e)) b.2
  fun v => if (z v).1=b.1 then (a.1,.plus (z v).2 shift) else z v
def forest : List E → Forest V E
  | [] => fun v => (v,.nil)
  | e::es => link g (forest es) e
theorem linked (es : List E) (e : E) (he : e ∈ es) :
    (forest g es (g.src e)).1=(forest g es (g.dst e)).1 := by
  induction es with
  | nil => contradiction
  | cons f es ih =>
    rw [forest]
    rcases List.mem_cons.mp he with rfl|ht
    · simp only [link,if_true]; split <;> rfl
    · have hh := ih ht
      simp only [link,hh]
      split <;> first | rfl | exact hh
theorem roots (es : List E) (c : V → Int) (x y : V)
    (h : (forest g es x).1=(forest g es y).1) :
    let w := fun e => c (g.dst e)-c (g.src e)
    pair w (forest g es x).2 - c x = pair w (forest g es y).2 - c y := by
  induction es generalizing x y with
  | nil => change x=y at h; subst y; rfl
  | cons e es ih =>
    simp only [forest,link] at h ⊢
    split at h <;> split at h
    · rename_i hx hy
      have := ih _ _ (hx.trans hy.symm)
      simp only [hx,hy,if_true,pair] at *; omega
    · rename_i hx hy
      have := ih _ _ hx
      have := ih _ _ h
      simp only [hx,hy,if_true,if_false,pair] at *; omega
    · rename_i hx hy
      have := ih _ _ hy
      have := ih _ _ h
      simp only [hx,hy,if_true,if_false,pair] at *; omega
    · rename_i hx hy
      simp only [hx,hy,if_false]
      exact ih _ _ h
theorem fromPrimal (es : List E) (he : ∀ e, e ∈ es) (hp : primal g) : spans g := by
  intro s hs
  refine ⟨fun v => pair (fun e => sign (s e)) (forest g es v).2,?_⟩
  intro e
  let x := Chain.minus (.minus (forest g es (g.dst e)).2 (forest g es (g.src e)).2) (.edge e)
  have hz : boundaryZero g x := by
    intro c
    have := roots g es c _ _ (linked g es e (he e))
    simp only [x,pair] at *; omega
  exact annihilate g s hs x (hp x hz)
end Two
