import Selected
namespace Basis
open Chain Rank Cut Layout Linear
abbrev Q := Five Vertex
def rows (l : List Q) : List Row := l.map circ
def delta {α : Type} [DecidableEq α] (a b x y : α) : Int :=
  (if a=x ∧ b=y then 1 else 0) - (if a=y ∧ b=x then 1 else 0)
def tri {α : Type} [DecidableEq α] : List (Five α) → Bool
  | [] => true
  | q::qs =>
    let d := delta q.2.2.2.2 q.1
    decide (circ q d%3≠0) && qs.all (fun t => circ t d%3==0) && tri qs
theorem localTri : ∀ m : Bool, tri (localList m)=true := by native_decide
theorem localOK : ∀ m : Bool, (localList m).all (fun q =>
    let (a,c,d,e,f) := q
    decide (Internal m a c ∧ Internal m c d ∧ Internal m d e ∧ Internal m e f ∧
       Internal m f a ∧ [a,c,d,e,f].Nodup))=true := by native_decide
theorem localValid (m : Bool) (q) (h : q ∈ localList m) : valid5 (Internal m) q := by
  obtain ⟨a,c,d,e,f⟩ := q
  unfold valid5
  exact of_decide_eq_true (List.all_eq_true.mp (localOK m) _ h)
def inside (i : Nat) (j : Nat) : Vertex := (i,j)
def units (b i : Nat) := (localList (mid b i)).map (lift5 (inside i))
def L (i j : Nat) : Vertex := (i,start i+j)
def R (i j : Nat) : Vertex := (i+1,j)
def joins5 (i : Nat) : List Q :=
  let l := L i
  let r := R i
  [(l 5,l 4,r 3,r 4,r 5),(l 4,l 3,l 2,r 4,r 3),(l 3,l 2,l 1,r 2,r 1),
   (l 2,l 1,r 2,r 3,r 4),(l 1,l 0,r 0,r 1,r 2)]
def below (i : Nat) (u v : Vertex) := u.1<i ∧ v.1<i
theorem extend {i : Nat} {qs : List (Five Nat)} {tail : List Q}
    (ht : tri qs=true) (hi : independent (rows tail))
    (hb : ∀ t ∈ tail, valid5 (below i) t) :
    independent (rows (qs.map (lift5 (inside i)) ++ tail)) := by
  induction qs with
  | nil => exact hi
  | cons q qs ih =>
    simp only [tri,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ht
    let d := delta q.2.2.2.2 q.1
    let w : Form := fun x y => if x.1=i ∧ y.1=i then d x.2 y.2 else 0
    have eval (t : Five Nat) : circ (lift5 (inside i) t) w=circ t d := by
      rcases t with ⟨a,c,e,f,g⟩; simp [circ,lift5,inside,w]
    refine ⟨⟨w,?_,?_,?_⟩,ih ht.2⟩
    · intro x y
      have hd (a b : Nat) : d b a = -d a b := by simp only [d,delta]; omega
      by_cases h : x.1=i ∧ y.1=i
      · simp [w,h.1,h.2,hd x.2 y.2]
      · simp [w,h,show ¬(y.1=i ∧ x.1=i) from fun a => h a.symm]
    · rw [eval]; exact of_decide_eq_true ht.1.1
    · intro f hf
      obtain ⟨t,ht',rfl⟩ := List.mem_map.mp hf
      rcases List.mem_append.mp ht' with h|h
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
        rw [eval]; exact ht.1.2 u hu
      · obtain ⟨a,c,e,f,g⟩ := t
        obtain ⟨p,r,s,t,_u,_⟩ := hb _ h
        unfold below at *
        simp [circ,w,show a.1≠i by omega,show c.1≠i by omega,
          show e.1≠i by omega,show f.1≠i by omega,show g.1≠i by omega]
def blocks (b : Nat) : Nat → List Q
  | 0 => []
  | i+1 => units b i ++ blocks b i
def seams : Nat → List Q
  | 0 => []
  | i+1 => joins5 i ++ seams i
def basis (b : Nat) := seams (b-1) ++ blocks b b
theorem inBlocks (b n : Nat) (q : Q) : q ∈ blocks b n ↔ ∃ i, i<n ∧ q ∈ units b i := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks,List.mem_append,ih]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨n,by omega,h⟩
      · exact ⟨i,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases he : i=n
      · exact Or.inl (he ▸ h)
      · exact Or.inr ⟨i,by omega,h⟩
theorem inSeams (n : Nat) (q : Q) : q ∈ seams n ↔ ∃ i, i<n ∧ q ∈ joins5 i := by
  induction n with
  | zero => simp [seams]
  | succ n ih =>
    rw [seams,List.mem_append,ih]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨n,by omega,h⟩
      · exact ⟨i,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases he : i=n
      · exact Or.inl (he ▸ h)
      · exact Or.inr ⟨i,by omega,h⟩
theorem blockInd (b n : Nat) : independent (rows (blocks b n)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    apply extend (localTri _) ih
    intro t h
    obtain ⟨i,hi,h⟩ := (inBlocks b n _).mp h
    obtain ⟨⟨a,c,d,e,f⟩,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,_,_,_,hn⟩ := localValid _ _ hq
    simp [valid5,below,inside,lift5,hi] at *
    exact hn
end Basis
