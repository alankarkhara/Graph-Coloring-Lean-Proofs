import Regular
namespace Grid
open V Node
set_option maxHeartbeats 3000000
def west (t i r : Nat) := if i=0 then Left t r else base (hor r (i-1))
def east (t i r : Nat) := if i=6*t+4 then Right t r else base (hor r (i+1))
def south (t i r : Nat) := if r=0 then Btm t i else dn i r
def north (t i r : Nat) := if r=6*t then Top t i else up i r
theorem originalDegree (t i r : Nat) (ht : 0<t) (hi : i≤6*t+4) (hr : r≤6*t) :
    degree4 t (base (hor r i)) := by
  refine ⟨[west t i r,east t i r,south t i r,north t i r],?_,rfl,?_⟩
  · have l1 : Left t r ≠ Btm t i := by
      unfold Left Btm
      split <;> intro k <;> have := riInj (by omega) (by omega) k <;> simp_all
    have l2 : Left t r ≠ Top t i := by
      unfold Left Top
      split <;> intro k <;> have z := riInj (by omega) (by omega) k <;> simp at z <;> omega
    have r1 : Right t r ≠ Btm t i := by
      unfold Right Btm
      split <;> intro k <;> have z := riInj (by omega) (by omega) k <;> simp at z <;> omega
    have r2 : Right t r ≠ Top t i := by
      unfold Right Top
      split <;> intro k <;> have z := riInj (by omega) (by omega) k <;> simp at z <;> omega
    have a (v) : Left t r ≠ base v := by unfold Left; split <;> simp [ri]
    have b (v) : Right t r ≠ base v := by unfold Right; split <;> simp [ri]
    have c (v) : base v ≠ Btm t i := by simp [Btm,ri]
    have d (v) : base v ≠ Top t i := by simp [Top,ri]
    have k (j) (nr : r≠0) : base (hor r j) ≠ dn i r := by
      unfold hor dn; split <;> split <;> simp <;> omega
    have m (j) : base (hor r j) ≠ up i r := by
      unfold hor up; split <;> split <;> simp <;> omega
    have h (nr : r≠0) : dn i r ≠ up i r := by unfold dn up; split <;> simp <;> omega
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true]
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
    · unfold west east; split <;> split <;> first | omega | exact a _ | exact Ne.symm (b _) | (simp [horizEq]; omega)
    · unfold west south; split <;> split <;> first | exact l1 | exact a _ | exact c _ | exact k _ (by omega)
    · unfold west north; split <;> split <;> first | exact l2 | exact a _ | exact d _ | exact m _
    · unfold east south; split <;> split <;> first | exact r1 | exact b _ | exact c _ | exact k _ (by omega)
    · unfold east north; split <;> split <;> first | exact r2 | exact b _ | exact d _ | exact m _
    · unfold south north; split <;> split <;> first | omega | exact Ne.symm (c _) | exact d _ | exact h (by omega)
  intro x
  rw [baseEq,originalEdges _ _ _ hi hr,sideHooks hi hr]
  simp only [List.mem_cons,List.not_mem_nil,or_false,horizontalN,sideSpec,west,east,south,north]
  rw [show (i>0) ↔ ¬i=0 by omega,show (i<6*t+4) ↔ ¬i=6*t+4 by omega,show (r>0) ↔ ¬r=0 by omega,show (r<6*t) ↔ ¬r=6*t by omega]
  by_cases u : i=0 <;> by_cases v : i=6*t+4 <;> by_cases w : r=0 <;> by_cases z : r=6*t <;>
    simp [u,v,w,z,or_comm,or_left_comm,or_assoc] <;> first | omega | simp_all [or_comm,or_left_comm,or_assoc]
theorem localDeg : Red.labels.all (fun i =>
    decide ((Red.adj i).length + (if i<6 then 1 else 0)=4)) = true := by native_decide
theorem boxDegree (t i a : Nat) (hi : i<bc t) (ha : a<24) : degree4 t (box i a) := by
  let l := (Red.adj a).map (box i)
  have m : a ∈ Red.labels := List.mem_range.mpr ha
  have n := List.all_eq_true.mp Red.data.2.2.2 _ m
  simp only [Bool.and_eq_true,decide_eq_true_eq] at n
  have nd : l.Nodup := List.pairwise_map.mpr (List.Pairwise.imp (fun k eq => k (box.inj eq).2) n.1.1.2)
  have eq := of_decide_eq_true (List.all_eq_true.mp localDeg _ m)
  let extra := if a<6 then [base (site t i a)] else []
  refine ⟨l++extra,?_,?_,?_⟩
  · refine List.pairwise_append.mpr ⟨nd,by dsimp only [extra]; split <;> simp,?_⟩
    intro x hx y hy z
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    subst y; dsimp only [extra] at hy; split at hy <;> simp at hy
  · rw [List.length_append]
    dsimp [extra,l]
    split <;> rename_i h <;> simp [h] at eq ⊢ <;> omega
  intro x
  have k (j : Nat) : j ∈ Red.adj a ↔ j<24 ∧ ((a,j) ∈ Wide.edges ∨ (j,a) ∈ Wide.edges) := by
    rw [eq_of_beq (List.all_eq_true.mp Red.exactAdj _ m)]
    simp [Red.labels,Red.near,List.contains_iff_exists_mem_beq]
  cases x with
  | base y =>
    have v (h : a<6) : live t (site t i a) := realSite _ _ _ hi h
    by_cases h : a<6
    · simp [l,extra,h,nbr,liveN,wire,joinAt,layout,hi]
      constructor
      · intro e; subst y; exact ⟨v h,rfl⟩
      · exact fun h => h.2.symm
    · simp [l,extra,h,nbr,liveN,wire,joinAt]
  | box j r =>
    have f : box j r ∉ extra := by dsimp only [extra]; split <;> simp
    rw [List.mem_append,or_iff_left f]
    constructor
    · intro w
      obtain ⟨p,hp,e⟩ := List.mem_map.mp w
      cases e
      exact ⟨⟨hi,((k r).mp hp).1⟩,rfl,((k r).mp hp).2⟩
    · rintro ⟨⟨_,hr⟩,rfl,z⟩
      exact List.mem_map.mpr ⟨_,(k r).mpr ⟨hr,z⟩,rfl⟩
theorem regular (t : Nat) (ht : 0<t) (v : Node) (hv : liveN t v) : degree4 t v := by
  match v with
  | base (.e i r) =>
    obtain ⟨h,k⟩ := hv
    have m := originalDegree t (2*i) r ht (by omega) k
    rwa [hor,if_pos (by omega),show 2*i/2=i by omega] at m
  | base (.o i r) =>
    obtain ⟨h,k⟩ := hv
    have m := originalDegree t (2*i+1) r ht (by omega) k
    rwa [hor,if_neg (by omega),show (2*i+1)/2=i by omega] at m
  | base (.s i r) => exact subDegree _ _ _ hv.1 hv.2
  | box i a => exact boxDegree _ _ _ hv.1 hv.2
#print axioms regular
end Grid
