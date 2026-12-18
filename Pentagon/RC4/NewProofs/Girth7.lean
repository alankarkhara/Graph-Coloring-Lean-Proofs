import CoreSmall
import Degree
namespace Grid
open Node V
set_option maxHeartbeats 3000000
variable {t : Nat}
abbrev WN (t : Nat) := wire (layout t)
theorem triJoin {v : V} {i a : Nat} {x : Node}
    (h : WN t (base v) (box i a)) (k : WN t (box i a) x)
    (m : WN t x (base v)) (p : base v ≠ x) (q : box i a ≠ x) : False := by
  change joinAt (layout t) v i a at h
  cases x with
  | base u => exact p (congrArg base (h.2.2.symm.trans k.2.2))
  | box j b =>
    obtain ⟨rfl,z⟩ := k
    exact ((siteApart h.1 h.2.1 m.2.1 (fun e => q (by rw [e]))).1 (h.2.2.trans m.2.2.symm)).1 z
theorem squareJoin {v : V} {i a : Nat} {x y : Node}
    (h : WN t (base v) (box i a)) (k : WN t (box i a) x)
    (m : WN t x y) (n : WN t y (base v))
    (p : base v ≠ x) (q : box i a ≠ x) (r : box i a ≠ y) (_s : base v ≠ y)
    (hx : liveN t x) : False := by
  change joinAt (layout t) v i a at h
  cases x with
  | base u => exact p (congrArg base (h.2.2.symm.trans k.2.2))
  | box j b =>
    obtain ⟨rfl,z⟩ := k
    cases y with
    | base u =>
      have l := siteApart h.1 m.2.1 h.2.1 (fun e => q (by rw [e]))
      have g : edge (site t i b) (site t i a) := by
        change edge ((layout t).endpoint i b) ((layout t).endpoint i a)
        rw [m.2.2,h.2.2]; exact n
      exact l.2 g (Or.symm z)
    | box j c =>
      obtain ⟨rfl,u⟩ := m
      exact ((siteApart h.1 h.2.1 n.2.1 (fun e => r (by rw [e]))).1
        (h.2.2.trans n.2.2.symm)).2 b hx.2 ⟨z,u⟩
theorem triangle {a b c : Node} (ha : liveN t a) (hb : liveN t b) (hc : liveN t c)
    (u : WN t a b) (v : WN t b c) (w : WN t c a) (nd : [a,b,c].Nodup) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  cases a <;> cases b <;> cases c
  · exact noTri _ _ _ u v w
  · exact triJoin v w u (Ne.symm nd.1.1) (Ne.symm nd.1.2)
  · exact triJoin u v w nd.1.2 nd.2.1
  · exact triJoin u v w nd.1.2 nd.2.1
  · exact triJoin w u v (Ne.symm nd.2.1) nd.1.1
  · exact triJoin v w u (Ne.symm nd.1.1) (Ne.symm nd.1.2)
  · exact triJoin w u v (Ne.symm nd.2.1) nd.1.1
  · obtain ⟨rfl,x⟩ := u
    obtain ⟨rfl,y⟩ := v
    exact (boxSafe ha.2 hb.2 hc.2 x y (fun e => nd.1.2 (by rw [e]))).1 w.2
theorem square {a b c d : Node} (ha : liveN t a) (hb : liveN t b) (hc : liveN t c) (hd : liveN t d)
    (u : WN t a b) (v : WN t b c) (w : WN t c d) (z : WN t d a) (nd : [a,b,c,d].Nodup) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have ab := nd.1.1
  have ac := nd.1.2.1
  have ad := nd.1.2.2
  have bc := nd.2.1.1
  have bd := nd.2.1.2
  have cd := nd.2.2.1
  cases a <;> cases b <;> cases c <;> cases d
  · exact noSquare _ _ _ _ u v w z (fun e => ac (congrArg base e)) (fun e => bd (congrArg base e))
  · exact squareJoin w z u v (Ne.symm ac) (Ne.symm ad) (Ne.symm bd) (Ne.symm bc) ha
  · exact squareJoin v w z u bd cd (Ne.symm ac) (Ne.symm ab) hd
  · exact squareJoin v w z u bd cd (Ne.symm ac) (Ne.symm ab) hd
  · exact squareJoin u v w z ac bc bd ad hc
  · exact squareJoin u v w z ac bc bd ad hc
  · exact squareJoin u v w z ac bc bd ad hc
  · exact squareJoin u v w z ac bc bd ad hc
  · exact squareJoin z u v w (Ne.symm bd) ab ac (Ne.symm cd) hb
  · exact squareJoin w z u v (Ne.symm ac) (Ne.symm ad) (Ne.symm bd) (Ne.symm bc) ha
  · exact squareJoin v w z u bd cd (Ne.symm ac) (Ne.symm ab) hd
  · exact squareJoin v w z u bd cd (Ne.symm ac) (Ne.symm ab) hd
  · exact squareJoin z u v w (Ne.symm bd) ab ac (Ne.symm cd) hb
  · exact squareJoin w z u v (Ne.symm ac) (Ne.symm ad) (Ne.symm bd) (Ne.symm bc) ha
  · exact squareJoin z u v w (Ne.symm bd) ab ac (Ne.symm cd) hb
  · obtain ⟨rfl,x⟩ := u
    obtain ⟨rfl,y⟩ := v
    obtain ⟨rfl,l⟩ := w
    exact (boxSafe ha.2 hb.2 hc.2 x y (fun e => ac (by rw [e]))).2 _ hd.2 l (fun e => bd (by rw [e])) z.2
#print axioms square
end Grid
