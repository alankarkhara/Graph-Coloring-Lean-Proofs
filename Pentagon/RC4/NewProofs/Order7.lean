import Normal
namespace Grid
open Node V
set_option maxHeartbeats 2500000
def rect (c : Nat → Nat → Node) (w h : Nat) :=
  (List.range w).bind (fun i => (List.range h).map (c i))
theorem rectLen (c : Nat → Nat → Node) (w h : Nat) : (rect c w h).length=w*h := by
  have aux (l : List Nat) : (l.bind (fun i => (List.range h).map (c i))).length=l.length*h := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.bind_cons,List.length_append,List.length_map,List.length_range,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  simpa [rect] using aux (List.range w)
theorem rectNd (c : Nat → Nat → Node) (w h : Nat)
    (inj : ∀ i j k l, c i j=c k l → i=k ∧ j=l) : (rect c w h).Nodup := by
  have aux (l : List Nat) (n : l.Nodup) :
      (l.bind (fun i => (List.range h).map (c i))).Nodup := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨nx,nd⟩ := List.nodup_cons.mp n
      rw [List.bind_cons]
      apply List.pairwise_append.mpr
      refine ⟨List.pairwise_map.mpr ((List.nodup_range h).imp (fun e z => e (inj _ _ _ _ z).2)),ih nd,?_⟩
      intro a ha b hb e
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨i,m,k⟩ := List.mem_bind.mp hb
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp k
      exact nx ((inj _ _ _ _ e).1.symm ▸ m)
  exact aux _ (List.nodup_range w)
def vertices (t : Nat) :=
  rect (fun i r => base (e i r)) (3*t+3) (6*t+1) ++
  rect (fun i r => base (o i r)) (3*t+2) (6*t+1) ++
  rect (fun i r => base (s i r)) (3*t+2) (6*t) ++ rect box (bc t) 24
theorem order (t : Nat) : (vertices t).length=count t := by
  simp only [vertices,List.length_append,rectLen,count]
  rw [←Nat.add_mul,show 3*t+3+(3*t+2)=6*t+5 by omega,Nat.mul_comm (bc t) 24]
theorem enumerates (t : Nat) (v : Node) : v ∈ vertices t ↔ liveN t v := by
  match v with
  | base (.e _ _) | base (.o _ _) | base (.s _ _) | box _ _ =>
    simp [vertices,rect,List.mem_bind,List.mem_map,liveN,live] <;> omega
theorem once (t : Nat) : (vertices t).Nodup := by
  have a := rectNd (fun i r => base (e i r)) (3*t+3) (6*t+1) (by simp)
  have b := rectNd (fun i r => base (o i r)) (3*t+2) (6*t+1) (by simp)
  have c := rectNd (fun i r => base (s i r)) (3*t+2) (6*t) (by simp)
  have d := rectNd box (bc t) 24 (by simp)
  unfold vertices
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨a,b,?_⟩,c,?_⟩,d,?_⟩ <;>
    intro x h y k eq <;> subst y <;> simp only [List.mem_append,rect,List.mem_bind,List.mem_map] at h k <;>
    obtain ⟨i,_,r⟩ := k <;> obtain ⟨j,_,rfl⟩ := r <;> simp at h
#print axioms once
end Grid
