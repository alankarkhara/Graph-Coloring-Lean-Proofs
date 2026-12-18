import Connected
set_option synthInstance.maxSize 4096
namespace Layout
open Rank Chain Cut Boundary
def Coloring (b : Nat) (s : State) :=
  (∀ x, valid b x → s x.1 x.2 < 3) ∧
  ∀ x y, adj b x y → s x.1 x.2 ≠ s y.1 y.2
theorem portsWord {m : Bool} (c : Block) (o : Nat) (ho : o=0 ∨ o=6 ∧ m=true)
    (hc : ∀ j, j<size m → c j<3)
    (hp : ∀ u v, Internal m u v → c u≠c v) :
    ws.contains ((List.range 6).map (fun i => c (o+i))) = true := by
  have check : ∀ a b d e f g : Fin 3, a.val≠b.val → b.val≠d.val → d.val≠e.val →
      e.val≠f.val → f.val≠g.val → ws.contains [a.val,b.val,d.val,e.val,f.val,g.val]=true := by
    native_decide
  have bound (i : Nat) (hi : i<6) : o+i<size m := by unfold size; split <;> omega
  let v := fun (i : Nat) (hi : i<6) => (⟨c (o+i),hc _ (bound i hi)⟩ : Fin 3)
  refine check (v 0 (by decide)) (v 1 (by decide)) (v 2 (by decide)) (v 3 (by decide))
    (v 4 (by decide)) (v 5 (by decide)) ?_ ?_ ?_ ?_ ?_
  all_goals apply hp; cases m <;> rcases ho with rfl|⟨rfl,hm⟩ <;> first | contradiction | decide
theorem labels {m : Bool} {u v : Nat} (h : Internal m u v) : u<size m ∧ v<size m := by
  have check : ∀ r : Bool, (links r).all (fun e => e.1<size r && e.2<size r) = true := by native_decide
  rcases h with h|h
  · simpa using List.all_eq_true.mp (check m) (u,v) h
  · exact And.symm (by simpa using List.all_eq_true.mp (check m) (v,u) h)
theorem equivalence (b : Nat) (s : State) : Coloring b s ↔ GoodChain b s := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hc (j : Nat) (hj : j<size (mid b i)) : s i j<3 := h.1 (i,j) ⟨hi,hj⟩
      have hp (u v : Nat) (he : Internal (mid b i) u v) : s i u≠s i v :=
        h.2 (i,u) (i,v) ⟨⟨hi,(labels he).1⟩,⟨hi,(labels he).2⟩,Or.inl ⟨rfl,he⟩⟩
      unfold good lastW
      rw [roleMid b i hi]
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩,?_⟩,?_⟩
      · intro j hj
        exact decide_eq_true (hc j (List.mem_range.mp hj))
      · rintro ⟨u,v⟩ he
        simpa using hp u v (Or.inl he)
      · simpa [first] using portsWord _ 0 (Or.inl rfl) hc hp
      · have hh := portsWord _ (if mid b i then 6 else 0) (by cases mid b i <;> simp) hc hp
        cases he : mid b i <;> simpa [he] using hh
    · intro i hi
      have hv : i<b := by omega
      have hs : (if role b i == 1 then 6 else 0) = start i := by
        rw [roleMid b i hv]
        by_cases hz : i=0 <;> simp [mid,start,hz,hi]
      have ht (j : Nat) (hj : j<6) : s i (start i+j) ≠ s (i+1) (perm j) := by
        apply h.2 (i,start i+j) (i+1,perm j)
        refine ⟨⟨hv,?_⟩,⟨hi,?_⟩,Or.inr (Or.inl ⟨j,hj,rfl,rfl,rfl⟩)⟩
        · change start i+j<size (mid b i)
          unfold start size
          split <;> split <;> omega
        · change perm j<size (mid b (i+1))
          have := permRange hj
          unfold size
          split <;> omega
      unfold joinW lastW first matchPaths
      have he (j : Nat) : (if role b i == 1 then 6+j else j) = start i+j := by
        rw [← hs]; split <;> simp
      simp only [he]
      apply List.all_eq_true.mpr
      intro e he'
      have hh : e=(0,0) ∨ e=(2,1) ∨ e=(4,2) ∨ e=(1,3) ∨ e=(3,4) ∨ e=(5,5) := by
        change e ∈ [(0,0),(2,1),(4,2),(1,3),(3,4),(5,5)] at he'
        simpa using he'
      rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [show List.range 6=[0,1,2,3,4,5] by decide]
      all_goals first | exact ht 0 (by decide) | exact ht 1 (by decide) | exact ht 2 (by decide) | exact ht 3 (by decide) | exact ht 4 (by decide) | exact ht 5 (by decide)
  · intro h
    refine ⟨?_,fun _ _ he => proper h he⟩
    rintro ⟨i,j⟩ ⟨hi,hj⟩
    have hc := h.1 i hi
    unfold good at hc
    simp only [Bool.and_eq_true,roleMid b i hi] at hc
    exact of_decide_eq_true (List.all_eq_true.mp hc.1.1.1 j (List.mem_range.mpr hj))
end Layout
