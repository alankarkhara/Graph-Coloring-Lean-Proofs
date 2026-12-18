import Linear7
namespace Matrix7
open Grid
def ternary (n : Nat) := wordsOf ([0,1,2] : List Int) n
def evals (l : List Row) (w : Form) := l.map (fun f => f w%3)
def LinearList (l : List Row) := ∀ f ∈ l, linear f
theorem ternaryData (n : Nat) :
    (ternary n).Nodup ∧ (ternary n).length=3^n ∧ ∀ x ∈ ternary n, x.length=n := by
  induction n with
  | zero => simp [ternary,wordsOf]
  | succ n ih =>
    obtain ⟨d,k,m⟩ := ih
    change (([0,1,2] : List Int).bind (fun a => (ternary n).map (List.cons a))).Nodup ∧ _
    refine ⟨cart _ _ List.cons (by decide) d (by simp),?_,?_⟩
    · change (([0,1,2] : List Int).bind (fun a => (ternary n).map (List.cons a))).length=_
      simp [List.bind_cons,k,Nat.pow_succ]; omega
    intro x hx
    rw [ternary,wordsOf] at hx
    obtain ⟨a,_,h⟩ := List.mem_bind.mp hx
    obtain ⟨y,u,rfl⟩ := List.mem_map.mp h
    exact congrArg Nat.succ (m y u)
theorem rangeEval (l : List Row) (w : Form) : evals l w ∈ ternary l.length := by
  have m : ∀ x ∈ evals l w, x ∈ ([0,1,2] : List Int) := by
    intro x hx
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
    simp; omega
  simpa only [evals,List.length_map,ternary] using coveredWords _ _ m
theorem adjust {l : List Row} (ll : LinearList l) {v : Form} (z : zero l v)
    (w : Form) : evals l (plus w v)=evals l w ∧ evals l (minus w v)=evals l w := by
  constructor <;> apply List.map_congr_left <;> intro f hf <;>
    obtain ⟨a,b⟩ := ll f hf w v <;> have := z f hf <;> omega
theorem onto (l : List Row) (ll : LinearList l) (hi : independent l) :
    ∀ x ∈ ternary l.length, ∃ w, anti w ∧ evals l w=x := by
  induction l with
  | nil =>
    intro x hx
    simp [ternary,wordsOf] at hx
    exact ⟨fun _ _ => 0,by simp [anti],by simp [evals,hx]⟩
  | cons f l ih =>
    intro x hx
    obtain ⟨⟨v,hv,n,z⟩,i⟩ := hi
    have tl : LinearList l := fun g hg => ll g (by simp [hg])
    rw [List.length_cons,ternary,wordsOf] at hx
    obtain ⟨a,r,u⟩ := List.mem_bind.mp hx
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp u
    obtain ⟨w,hw,e⟩ := ih tl i y m
    obtain ⟨p,q⟩ := adjust tl z w
    obtain ⟨b,c⟩ := ll f (by simp) w v
    simp at r
    have choice : f w%3=a ∨ f (plus w v)%3=a ∨ f (minus w v)%3=a := by
      have u : f w%3=0 ∨ f w%3=1 ∨ f w%3=2 := by omega
      have j : f v%3=1 ∨ f v%3=2 := by omega
      rcases u with u|u|u <;> rcases j with j|j <;> omega
    rcases choice with h|h|h
    · exact ⟨w,hw,congr (congrArg List.cons h) e⟩
    · exact ⟨_,addAnti hw hv,congr (congrArg List.cons h) (p.trans e)⟩
    exact ⟨_,subAnti hw hv,congr (congrArg List.cons h) (q.trans e)⟩
theorem diffZero (l : List Row) (ll : LinearList l) (u v : Form) :
    evals l u=evals l v ↔ zero l (minus u v) := by
  rw [evals,evals,List.map_inj_left]
  constructor <;> intro h f hf <;> have := h f hf <;> have := (ll f hf u v).2 <;> omega
theorem compareLength (a b : List Row) (la : LinearList a) (lb : LinearList b)
    (ia : independent a) (h : ∀ w, anti w → zero b w → zero a w) :
    a.length ≤ b.length := by
  have pick (x : List Int) : ∃ w, x ∈ ternary a.length → anti w ∧ evals a w=x := by
    by_cases m : x ∈ ternary a.length
    · obtain ⟨w,k⟩ := onto a la ia x m
      exact ⟨w,fun _ => k⟩
    exact ⟨fun _ _ => 0,fun e => (m e).elim⟩
  let f := fun x => Classical.choose (pick x)
  have nd := ndImage (ternary a.length) (fun x => evals b (f x)) (ternaryData _).1 (by
    intro x hx y hy e
    obtain ⟨u,m⟩ := Classical.choose_spec (pick x) hx
    obtain ⟨v,n⟩ := Classical.choose_spec (pick y) hy
    exact m.symm.trans (((diffZero a la _ _).mpr (h _ (subAnti u v)
        ((diffZero b lb _ _).mp e))).trans n))
  have k := Cut.subsetSize (m:=ternary b.length) nd (by
    intro x hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    exact rangeEval _ _)
  rw [List.length_map,(ternaryData _).2.1,(ternaryData _).2.1] at k
  exact Nat.le_of_not_gt (fun e => Nat.not_lt_of_ge k (Nat.pow_lt_pow_of_lt (by decide) e))
end Matrix7
