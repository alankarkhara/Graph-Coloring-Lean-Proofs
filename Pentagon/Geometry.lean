import Pentagon
namespace Chain
-- A matching edge is specified by its outgoing end and one of six indices.
def perm : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 1
  | 4 => 3
  | _ => 5

def cross (u v : Vertex) : Prop :=
  ∃ j : Nat, j < 6 ∧ u.2 = (if u.1 = 0 then 0 else 6) + j ∧
  v.1 = u.1 + 1 ∧ v.2 = perm j

-- Allow any internal edges. This supergraph contains the specified chain.
def edge (u v : Vertex) := u.1 = v.1 ∨ cross u v ∨ cross v u

theorem rev {u v : Vertex} (h : edge u v) : edge v u := by
  rcases h with h|h|h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem step {u v : Vertex} (h : edge u v) : near u.1 v.1 := by
  unfold near
  rcases h with h|⟨j,_,_,hj,_⟩|⟨j,_,_,hj,_⟩ <;> omega

theorem permFacts : ([0,1,2,3,4,5] : List Nat).all (fun i =>
    perm i < 6 && (List.range 6).all (fun j => perm i != perm j || i == j)) = true := by decide

theorem permRange {i : Nat} (h : i < 6) : perm i < 6 := by
  have hm : i ∈ [0,1,2,3,4,5] := by simp; omega
  have f := List.all_eq_true.mp permFacts i hm
  simp only [Bool.and_eq_true,decide_eq_true_eq] at f
  exact f.1

theorem permInj {i j : Nat} (hi : i < 6) (hj : j < 6)
    (h : perm i = perm j) : i = j := by
  have hm : i ∈ [0,1,2,3,4,5] := by simp; omega
  have f := List.all_eq_true.mp permFacts i hm
  simp only [Bool.and_eq_true] at f
  have g := List.all_eq_true.mp f.2 j (List.mem_range.mpr hj)
  simpa [h] using g

theorem incoming {a b c : Vertex} (x : cross a b) (y : cross c b) : a=c := by
  obtain ⟨i,hi,ui,bi,pi⟩ := x
  obtain ⟨j,hj,uj,bj,pj⟩ := y
  have eq := permInj hi hj (pi.symm.trans pj)
  have ac : a.1=c.1 := by omega
  apply Prod.ext ac
  rw [ui,uj,eq,ac]

theorem outgoing {a b c : Vertex} (x : cross b a) (y : cross b c) : a=c := by
  obtain ⟨i,_hi,ui,bi,pi⟩ := x
  obtain ⟨j,_hj,uj,bj,pj⟩ := y
  have eq : i=j := by omega
  exact Prod.ext (bi.trans bj.symm) (by rw [pi,pj,eq])

theorem noThrough {a b c : Vertex} (x : cross a b) (y : cross b c) : False := by
  obtain ⟨i,hi,_ui,bi,pi⟩ := x
  obtain ⟨j,hj,uj,bj,pj⟩ := y
  have := permRange hi
  rw [if_neg (show b.1 ≠ 0 by omega)] at uj
  omega

theorem nonconsecutive {a b c : Vertex} (x : edge a b) (y : edge b c) (ne : a ≠ c) :
    a.1=b.1 ∨ b.1=c.1 := by
  rcases x with h|u|u
  · exact Or.inl h
  · rcases y with h|v|v
    · exact Or.inr h
    · exact False.elim (noThrough u v)
    · exact False.elim (ne (incoming u v))
  · rcases y with h|v|v
    · exact Or.inr h
    · exact False.elim (ne (outgoing u v))
    · exact False.elim (noThrough v u)

structure SimpleFive (w : Walk5) : Prop where
  ab : edge w.a w.b
  bc : edge w.b w.c
  cd : edge w.c w.d
  de : edge w.d w.e
  ea : edge w.e w.a
  ac : w.a ≠ w.c
  bd : w.b ≠ w.d
  ce : w.c ≠ w.e
  da : w.d ≠ w.a
  eb : w.e ≠ w.b

theorem locality {w : Walk5} (h : SimpleFive w) : LocalWalk w :=
  ⟨step h.ab,step h.bc,step h.cd,step h.de,step h.ea,
   nonconsecutive h.ab h.bc h.ac,nonconsecutive h.bc h.cd h.bd,
   nonconsecutive h.cd h.de h.ce,nonconsecutive h.de h.ea h.da,
   nonconsecutive h.ea h.ab h.eb⟩

theorem graphBound (b : Nat) (hb : 2 ≤ b) (ws : List Walk5)
    (cycles : ∀ w ∈ ws, SimpleFive w)
    (viable : ∃ s, GoodChain b s ∧ ∀ w ∈ ws, runTest w s)
    (small : ∀ i, i < b → ∀ x y z,
      witnessPossible b ws i x → witnessPossible b ws i y → witnessPossible b ws i z →
      x = y ∨ x = z ∨ y = z) :
    ((48 + 30*(b-2)) + 71)/60 ≤ ws.length := by
  have h := pentagonBound b ws (fun w hw => locality (cycles w hw)) viable small
  omega
#print axioms graphBound
end Chain
