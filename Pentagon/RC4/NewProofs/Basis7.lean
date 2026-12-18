import Dimension7
namespace Matrix7
open Grid Grid.Seams Node
set_option maxHeartbeats 3000000
variable {t : Nat}
def circ (p : LiveRing t) : Row := fun w => sum5 w p.val.a p.val.c p.val.e p.val.f p.val.z
theorem circLin (p : LiveRing t) : linear (circ p) := by
  intro u v; simp only [circ,sum5,plus,minus]; constructor <;> omega
theorem thin (wds : List (List Node)) :
    ∃ l : List (LiveRing t), independent (l.map circ) ∧
      ∀ w, anti w → zero (l.map circ) w → ∀ p : LiveRing t, nodes p ∈ wds → circ p w%3=0 := by
  induction wds with
  | nil => exact ⟨[],by simp [independent]⟩
  | cons x xs ih =>
    obtain ⟨l,n,k⟩ := ih
    by_cases h : ∃ p : LiveRing t, nodes p=x ∧ ∃ w, anti w ∧ circ p w%3≠0 ∧ zero (l.map circ) w
    · obtain ⟨p,rfl,e⟩ := h
      refine ⟨p::l,⟨e,n⟩,?_⟩
      intro w a z q m
      rcases List.mem_cons.mp m with f|f
      · rw [nodesInj f]; exact z _ (by simp)
      exact k w a (fun g hg => z g (by simp [hg])) q f
    refine ⟨l,n,?_⟩
    intro w a z q m
    rcases List.mem_cons.mp m with f|f
    · exact Classical.byContradiction (fun r => h ⟨q,f,w,a,r,z⟩)
    exact k w a z q f
def FitsAll (t : Nat) (w : Form) (p : Node → Int) :=
  ∀ x y, liveN t x → liveN t y → WN t x y → (w x y-(p y-p x))%3=0
def vanish (t : Nat) (w : Form) :=
  ∀ x y, liveN t x → liveN t y → WN t x y → w x y%3=0
def gradient (p : Node → Int) : Form := fun x y => p y-p x
def cycle (t : Nat) (f : Row) := linear f ∧
  (∀ w, anti w → vanish t w → f w%3=0) ∧ ∀ p, f (gradient p)%3=0
theorem rowCycle (p : LiveRing t) : cycle t (circ p) := by
  refine ⟨circLin p,?_,fun x => exactClosed (t:=t) (w:=gradient x) ⟨x,by simp [gradient]⟩ p⟩
  intro w _ h
  exact exactClosed (t:=t) (w:=w) ⟨fun _ => 0,by simpa [vanish] using h⟩ p
theorem basisExists (t : Nat) :
    ∃ l : List (LiveRing t), independent (l.map circ) ∧ LinearList (l.map circ) ∧
      (∀ w, anti w → zero (l.map circ) w → Exact t w) ∧
      ∀ f, cycle t f → span (l.map circ) f := by
  obtain ⟨l,n,k⟩ := thin (t:=t) (wordsOf (vertices t) 5)
  have lin : LinearList (l.map circ) := by
    intro f hf
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hf
    exact circLin p
  have ker (w : Form) (a : anti w) (z : zero (l.map circ) w) : Exact t w := by
    apply integrateAll (fun x y => a y x)
    intro p
    exact k w a z p (coveredWords (vertices t) (nodes p) (fun x m => (enumerates t x).mpr (p.property x m)))
  refine ⟨l,n,lin,ker,?_⟩
  intro f hf
  apply separate lin n f hf.1
  intro w a z
  obtain ⟨p,e⟩ := ker w a z
  have ag : anti (gradient p) := by intro x y; unfold gradient; omega
  have u := hf.2.1 _ (subAnti a ag) e
  have v := hf.2.2 p
  have := (hf.1 w (gradient p)).2
  omega
def root : Node := base (.e 0 0)
def PathRow (t : Nat) (x : Node) (f : Row) :=
  linear f ∧ ∀ w p, FitsAll t w p → (f w-(p x-p root))%3=0
theorem paths {x : Node} (h : Reach t x) : liveN t x ∧ ∃ f, PathRow t x f := by
  induction h with
  | root => exact ⟨⟨by omega,by omega⟩,fun _ => 0,by simp [PathRow,linear,root]⟩
  | @step x y _ hy e ih =>
    obtain ⟨hx,f,a,k⟩ := ih
    refine ⟨hy,fun w => f w+w x y,?_,?_⟩
    · intro u v; obtain ⟨p,q⟩ := a u v; simp only [plus,minus] at *; constructor <;> omega
    intro w p hp
    have := hp x y hx hy e
    have := k w p hp
    dsimp only; omega
theorem pathRows (g : Geometry t) : ∃ f : Node → Row, ∀ x, liveN t x → PathRow t x (f x) := by
  have h (x : Node) : ∃ f, liveN t x → PathRow t x f := by
    by_cases k : liveN t x
    · obtain ⟨f,hf⟩ := (paths (g.connected x k)).2
      exact ⟨f,fun _ => hf⟩
    exact ⟨fun _ => 0,fun u => (k u).elim⟩
  exact ⟨fun x => Classical.choose (h x),fun x => Classical.choose_spec (h x)⟩
theorem augment (f : Node → Row) (hf : ∀ x, liveN t x → PathRow t x (f x))
    (l : List (LiveRing t)) (ind : independent (l.map circ)) (xs : List Node)
    (d : xs.Nodup) (lv : ∀ x ∈ xs, liveN t x ∧ x≠root) :
    independent (xs.map f ++ l.map circ) := by
  induction xs with
  | nil => exact ind
  | cons a xs ih =>
    obtain ⟨n,k⟩ := List.nodup_cons.mp d
    obtain ⟨u,r⟩ := lv a (by simp)
    let p : Node → Int := fun x => if x=a then 1 else 0
    have fit : FitsAll t (gradient p) p := by simp [FitsAll,gradient]
    refine ⟨⟨gradient p,?_,?_,?_⟩,ih k (fun x m => lv x (by simp [m]))⟩
    · intro x y; unfold gradient; omega
    · have z := (hf a u).2 _ _ fit
      have pa : p a=1 := by simp [p]
      have pr : p root=0 := by simp [p,Ne.symm r]
      omega
    intro g m
    rcases List.mem_append.mp m with j|j
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp j
      have z := (hf x (lv x (by simp [hx])).1).2 _ _ fit
      have ne : x≠a := by intro eq; subst x; contradiction
      have px : p x=0 := by simp [p,ne]
      have pr : p root=0 := by simp [p,Ne.symm r]
      omega
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp j
    exact (rowCycle x).2.2 p
end Matrix7
