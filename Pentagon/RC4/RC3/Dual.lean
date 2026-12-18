import Coloring
import Span
namespace Layout
open Rank Cut Chain
abbrev Form := Vertex → Vertex → Int
def closed5 (b : Nat) (w : Form) := ∀ a c d e f,
  adj b a c → adj b c d → adj b d e → adj b e f → adj b f a →
  [a,c,d,e,f].Nodup → (w a c + w c d + w d e + w e f + w f a)%3=0
theorem internalAdj {b i u v : Nat} (hi : i<b) (he : Internal (mid b i) u v) :
    adj b (i,u) (i,v) :=
  ⟨⟨hi,(labels he).1⟩,⟨hi,(labels he).2⟩,Or.inl ⟨rfl,he⟩⟩
def localW (w : Form) (i : Nat) : Weight := fun a c => w (i,a) (i,c)
def matchW (w : Form) (i j : Nat) := w (i,start i+j) (i+1,perm j)
set_option maxHeartbeats 3000000
theorem joins {w : Form} {b i : Nat} (ha : ∀ x y, w y x = -w x y)
    (hc : closed5 b w) (hi : i+1<b) :
    Rank.seam (localW w i) (localW w (i+1)) (start i) (matchW w i) := by
  let L := fun j => (i,start i+j)
  let R := fun (j : Nat) => (i+1,j)
  have link (j : Nat) (hj : j<6) : adj b (L j) (R (perm j)) := by
    refine ⟨⟨by change i<b; omega,?_⟩,⟨hi,?_⟩,Or.inr (Or.inl ⟨j,hj,rfl,rfl,rfl⟩)⟩
    · change start i+j<size (mid b i)
      unfold start size
      split <;> split <;> omega
    · change perm j<size (mid b (i+1))
      have := permRange hj
      unfold size
      split <;> omega
  have path (m : Bool) (s j : Nat) (hs : s=0 ∨ s=6 ∧ m=true) (hj : j<5) :
      Internal m (s+j) (s+(j+1)) := by
    have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    cases m <;> rcases hs with rfl|⟨rfl,hx⟩ <;> try contradiction
    all_goals rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
  have left (j : Nat) (hj : j<5) : adj b (L j) (L (j+1)) := by
    apply internalAdj (by omega)
    apply path _ _ _ _ hj
    by_cases hz : i=0 <;> simp [mid,start,hz,hi]
  have right (j : Nat) (hj : j<5) : adj b (R j) (R (j+1)) := by
    apply internalAdj hi
    simpa using path (mid b (i+1)) 0 j (Or.inl rfl) hj
  unfold Rank.seam localW matchW
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h := hc (L 0) (R 0) (R 1) (R 2) (L 1)
      (link 0 (by decide)) (right 0 (by decide)) (right 1 (by decide)) (flip (link 1 (by decide))) (flip (left 0 (by decide)))
      (by simp [L,R])
    rw [ha (L 1) (R 2), ha (L 0) (L 1)] at h
    simp only [L,R,perm] at h ⊢
    omega
  · have h := hc (L 1) (R 2) (R 3) (R 4) (L 2)
      (link 1 (by decide)) (right 2 (by decide)) (right 3 (by decide)) (flip (link 2 (by decide))) (flip (left 1 (by decide)))
      (by simp [L,R])
    rw [ha (L 2) (R 4), ha (L 1) (L 2)] at h
    simp only [L,R,perm] at h ⊢
    omega
  · have h := hc (L 1) (R 2) (R 1) (L 3) (L 2)
      (link 1 (by decide)) (flip (right 1 (by decide))) (flip (link 3 (by decide))) (flip (left 2 (by decide))) (flip (left 1 (by decide)))
      (by simp [L,R])
    rw [ha (R 1) (R 2), ha (L 3) (R 1), ha (L 2) (L 3), ha (L 1) (L 2)] at h
    simp only [L,R,perm] at h ⊢
    omega
  · have h := hc (L 2) (R 4) (R 3) (L 4) (L 3)
      (link 2 (by decide)) (flip (right 3 (by decide))) (flip (link 4 (by decide))) (flip (left 3 (by decide))) (flip (left 2 (by decide)))
      (by simp [L,R])
    rw [ha (R 3) (R 4), ha (L 4) (R 3), ha (L 3) (L 4), ha (L 2) (L 3)] at h
    simp only [L,R,perm] at h ⊢
    omega
  · have h := hc (L 4) (R 3) (R 4) (R 5) (L 5)
      (link 4 (by decide)) (right 3 (by decide)) (right 4 (by decide)) (flip (link 5 (by decide))) (flip (left 4 (by decide)))
      (by simp [L,R])
    rw [ha (L 5) (R 5), ha (L 4) (L 5)] at h
    simp only [L,R,perm] at h ⊢
    omega
theorem dual {b : Nat} {w : Form} (ha : ∀ x y, w y x = -w x y)
    (hc : closed5 b w) : ∃ p : Vertex → Int, ∀ x y, adj b x y →
      (w x y - (p y - p x))%3=0 := by
  have hw (i : Nat) (hi : i<b) : Anti (localW w i) ∧ Closed (mid b i) (localW w i) := by
    refine ⟨fun a c => ha (i,a) (i,c),?_⟩
    intro a c d e f h1 h2 h3 h4 h5 hn
    exact hc _ _ _ _ _ (internalAdj hi h1) (internalAdj hi h2) (internalAdj hi h3)
      (internalAdj hi h4) (internalAdj hi h5) (by simpa using hn)
  obtain ⟨f,hf,hg⟩ := spanDual b (localW w) (matchW w) hw (fun _ hi => joins ha hc hi)
  have step (x y : Vertex) (hy : valid b y) (he : cross x y) :
      (w x y - (f y.1 y.2 - f x.1 x.2))%3=0 := by
    rcases x with ⟨i,u⟩
    rcases y with ⟨j,v⟩
    simp only [cross] at he
    obtain ⟨k,hk,hu,hj,hv⟩ := he
    change u=start i+k at hu
    change j=i+1 at hj
    change v=perm k at hv
    subst u j v
    exact hg _ hy.1 k hk
  refine ⟨fun x => f x.1 x.2,?_⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ ⟨hx,hy,he|he|he⟩
  · obtain ⟨h,hm⟩ := he
    change i=j at h
    subst j
    rcases hm with hm|hm
    · exact useEdges (hf i hx.1) _ _ hm
    · exact backward (hw i hx.1).1 (useEdges (hf i hx.1) _ _ hm)
  · exact step _ _ hy he
  · have hh := step _ _ hx he
    rw [ha] at hh
    dsimp only at hh ⊢
    omega
#print axioms dual
end Layout
