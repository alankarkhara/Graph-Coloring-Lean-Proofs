import Patch
namespace Grid
set_option maxHeartbeats 2500000
structure Face where
  col : Nat
  row : Nat
  right : Bool
def view (f : Paint) (q : Face) : List C :=
  let i := q.col
  let r := q.row
  let j := if q.right then i+1 else i
  [f.even j r, f.odd i r, f.sub i r, f.odd i (r+1), f.even j (r+1)]
def owner (t : Nat) (q : Face) := t*(q.row/6) + q.col/3
def target (t z : Nat) : Face := ⟨3*(z%t)+1,6*(z/t)+2,false⟩
theorem own (t z : Nat) : owner t (target t z) = z := by
  simp only [target,owner]
  rw [show (6*(z/t)+2)/6=z/t by omega,show (3*(z%t)+1)/3=z%t by omega]
  exact Nat.div_add_mod z t
theorem valid (t z : Nat) (ht : t>0) (hz : z<t*t) :
    (target t z).col < 3*t+2 ∧ (target t z).row < 6*t := by
  have := Nat.mod_lt z ht
  have := Nat.div_lt_of_lt_mul hz
  simp only [target]; omega
def change (t z : Nat) (f : Paint) (p : Pattern) :=
  patch f p (target t z).col (target t z).row
theorem distant (t z : Nat) (f : Paint) (p : Pattern) (q : Face) (h : owner t q ≠ z) :
    view (change t z f p) q = view f q := by
  let x := (target t z).col
  let y := (target t z).row
  have outside : ¬(x≤q.col+1 ∧ q.col≤x+1 ∧ y≤q.row+2 ∧ q.row≤y+2) := by
    intro k
    simp only [x,y,target] at k
    apply h
    unfold owner
    rw [show q.row/6=z/t by omega,show q.col/3=z%t by omega]
    exact Nat.div_add_mod z t
  let j := if q.right then q.col+1 else q.col
  have dj : j=q.col ∨ j=q.col+1 := by dsimp only [j]; split <;> simp
  have e := Eout f p x y j q.row (by omega)
  have e' := Eout f p x y j (q.row+1) (by omega)
  have o := Oout f p x y q.col q.row (by omega)
  have o' := Oout f p x y q.col (q.row+1) (by omega)
  have d := Dout f p x y q.col q.row outside
  simp only [view,change,patch]
  rw [e,e',o,o',d]
def word (p : Pattern) := [p.a,p.b,p.c,p.d,p.e]
theorem written (t z : Nat) (f : Paint) (p : Pattern) :
    view (change t z f p) (target t z) = word p := by
  simp [view,change,target,patch,E,O,D,word]
def mark (w : List C) := w.findIdx (fun c => w.count c == 1)
def sample : Nat → Pattern
| 0 => ⟨2,0,1,0,1,by decide⟩
| 1 => ⟨1,2,0,1,0,by decide⟩
| 2 => ⟨0,1,2,0,1,by decide⟩
| 3 => ⟨1,0,1,2,0,by decide⟩
| _ => ⟨0,1,0,1,2,by decide⟩
theorem sample_ok (i : Nat) (hi : i<5) : mark (word (sample i))=i := by
  have h : (List.range 5).all (fun j => mark (word (sample j)) == j) = true := by decide
  exact eq_of_beq (List.all_eq_true.mp h i (List.mem_range.mpr hi))
def available (n : Nat) : List Nat → List Nat
| [] => List.range n
| a::l => (available n l).erase a
theorem avail (n : Nat) (l : List Nat) : (available n l).Nodup ∧
    n ≤ (available n l).length + l.length ∧
    ∀ i ∈ available n l, i<n ∧ i ∉ l := by
  induction l with
  | nil => simp [available,List.nodup_range]
  | cons a l ih =>
    rw [available]
    have nd := List.Nodup.sublist (List.erase_sublist (a:=a) (l:=available n l)) ih.1
    refine ⟨nd,?_,?_⟩
    · have := ih.2.1
      by_cases h : a ∈ available n l
      · rw [List.length_erase_of_mem h,List.length_cons]; omega
      · rw [List.erase_of_not_mem h,List.length_cons]; omega
    · intro i hi
      obtain ⟨h,k⟩ := ih.2.2 i (List.mem_of_mem_erase hi)
      have ne : i ≠ a := by
        intro e; subst i
        exact ih.1.not_mem_erase hi
      exact ⟨h,by simp [ne,k]⟩
def keeps (f u : Paint) (pins : List Face) := ∀ q ∈ pins, view u q=view f q
theorem simultaneous {t : Nat} (pins : List Face) (f : Paint) (hf : Proper t f)
    (p : Nat → Pattern) (l : List Nat) (nd : l.Nodup)
    (free : ∀ z ∈ l, z ∉ pins.map (owner t)) :
    ∃ u, Proper t u ∧ keeps f u pins ∧ ∀ z ∈ l, view u (target t z) = word (p z) := by
  induction l with
  | nil => exact ⟨f,hf,fun _ _ => rfl,by simp⟩
  | cons z l ih =>
    obtain ⟨notin,n⟩ := List.nodup_cons.mp nd
    obtain ⟨u,k,m,r⟩ := ih n (fun i hi => free i (by simp [hi]))
    refine ⟨change t z u (p z),patched _ _ _ _ k (by simp [target]),?_,?_⟩
    · intro q hq
      exact (distant t z u _ q (fun e => free z (by simp) (List.mem_map.mpr ⟨q,hq,e⟩))).trans (m q hq)
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact written _ _ _ _
      · rw [distant _ _ _ _ _ (by rw [own]; exact fun e => notin (e ▸ h))]
        exact r i h
theorem core {t : Nat} (ht : t>0) (pins : List Face) (f : Paint) (hf : Proper t f) :
    ∃ l : List Nat, l.Nodup ∧ t*t ≤ l.length + pins.length ∧
    (∀ z ∈ l, (target t z).col < 3*t+2 ∧ (target t z).row < 6*t) ∧
    ∀ a : Nat → Nat, (∀ z ∈ l, a z<5) →
      ∃ u, Proper t u ∧ keeps f u pins ∧ ∀ z ∈ l, mark (view u (target t z))=a z := by
  obtain ⟨n,b,h⟩ := avail (t*t) (pins.map (owner t))
  rw [List.length_map] at b
  refine ⟨_,n,b,fun z hz => valid _ _ ht (h z hz).1,?_⟩
  intro a ha
  obtain ⟨u,k,m,r⟩ := simultaneous pins f hf (fun z => sample (a z)) _ n (fun z hz => (h z hz).2)
  exact ⟨u,k,m,fun z hz => by rw [r z hz]; exact sample_ok _ (ha z hz)⟩
#print axioms core
end Grid
