import Girth
namespace Layout
open Chain Rank Cut Boundary
def degree (b i j : Nat) :=
  ((links (mid b i)).filter (fun e => e.1 == j || e.2 == j)).length +
  (if i=0 then 0 else ((List.range 6).filter (fun k => perm k == j)).length) +
  (if i+1<b then ((List.range 6).filter (fun k => start i + k == j)).length else 0)
theorem regular (b : Nat) (hb : 2≤b) (x : Vertex) (hx : valid b x) :
    degree b x.1 x.2=4 := by
  have check : ∀ u v : Bool, ∀ j : Fin 30, (u || v)=true → j.val<size (u && v) →
    ((links (u && v)).filter (fun e => e.1 == j.val || e.2 == j.val)).length +
    (if u then ((List.range 6).filter (fun k => perm k == j.val)).length else 0) +
    (if v then ((List.range 6).filter (fun k => (if u then 6 else 0) + k == j.val)).length else 0)
      = 4 := by native_decide
  have hj := hx.2
  unfold degree mid start
  unfold mid at hj
  by_cases h : x.1=0
  · skip
    simp [h] at hj
    simpa [h,show 1<b by omega,label] using check false true (label hx) rfl (by simpa [label] using hj)
  · by_cases hv : x.1+1<b
    · simpa [h,hv,label] using check true true (label hx) rfl (by simpa [h,hv,label] using hj)
    · simpa [h,hv,label] using check true false (label hx) rfl (by simpa [h,hv,label] using hj)
theorem hasPentagon (b : Nat) (hb : 2≤b) :
    ∃ x y z t u, [x,y,z,t,u].Nodup ∧ adj b x y ∧ adj b y z ∧ adj b z t ∧ adj b t u ∧ adj b u x := by
  have lift (i j : Nat) (hi : i<24) (hj : j<24) (he : Internal false i j) :
      adj b (0,i) (0,j) := by
    have hm : mid b 0=false := by simp [mid]
    exact ⟨⟨by change 0<b; omega,by simpa [hm,size] using hi⟩,
      ⟨by change 0<b; omega,by simpa [hm,size] using hj⟩,
      Or.inl ⟨rfl,by simpa [hm] using he⟩⟩
  refine ⟨(0,13),(0,16),(0,22),(0,17),(0,21),by decide,?_,?_,?_,?_,?_⟩
  all_goals apply lift <;> decide
theorem roleMid (b i : Nat) (hi : i<b) : (role b i == 1) = mid b i := by
  unfold role mid
  split
  · simp [*]
  · split
    · simp [*,Nat.lt_irrefl]
    · simp [*,show i+1<b by omega]
theorem properInternal {b i : Nat} {s : State} (h : GoodChain b s) (hi : i<b)
    (u v : Nat) (he : Internal (mid b i) u v) : s i u ≠ s i v := by
  have hg := h.1 i hi
  unfold good at hg
  simp only [Bool.and_eq_true,roleMid b i hi] at hg
  have hc : (links (mid b i)).all (fun e => s i e.1 != s i e.2) = true := hg.1.1.2
  rcases he with he|he
  · simpa using List.all_eq_true.mp hc (u,v) he
  · exact Ne.symm (by simpa using List.all_eq_true.mp hc (v,u) he)
theorem properCross {b : Nat} {s : State} {x y : Vertex} (h : GoodChain b s)
    (hy : valid b y) (he : cross x y) : s x.1 x.2 ≠ s y.1 y.2 := by
  obtain ⟨j,hj,hx,hb,hy'⟩ := he
  have hi : x.1+1<b := hb ▸ hy.1
  have hg := h.2 x.1 hi
  have hm : (perm j,j) ∈ indexed [0,2,4,1,3,5] := by
    have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  unfold joinW matchPaths at hg
  have hh := List.all_eq_true.mp hg _ hm
  rw [hx,hy',hb]
  have hn : x.1+1 ≠ b := by omega
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> by_cases hz : x.1=0 <;>
    simpa [lastW,first,role,hz,hn,show 1<b by omega,perm,show List.range 6=[0,1,2,3,4,5] by decide,start] using hh
theorem proper {b : Nat} {s : State} (h : GoodChain b s) {x y : Vertex} (he : adj b x y) :
    s x.1 x.2 ≠ s y.1 y.2 := by
  rcases he.2.2 with ⟨e,hi⟩|a|a
  · rw [← e]; exact properInternal h he.1.1 _ _ hi
  · exact properCross h he.2.1 a
  · exact Ne.symm (properCross h he.1 a)
#print axioms proper
end Layout
