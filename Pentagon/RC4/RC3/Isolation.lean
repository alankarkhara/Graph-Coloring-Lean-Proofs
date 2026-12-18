import EdgeList
namespace Layout
open Chain Cut Pinning
theorem addTotal {α : Type} (f : α → Nat) (xs ys : List α) :
    total f (xs++ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => change f a + total f (xs++ys) = f a+total f xs+total f ys; rw [ih,Nat.add_assoc]
theorem totalRange (f : Nat → Nat) (n : Nat) : total f (List.range n)=sum f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,addTotal,ih,sum]; simp [total]
theorem totalMap {α β : Type} (f : β → Nat) (g : α → β) (xs : List α) :
    total f (xs.map g)=total (fun i => f (g i)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [total,ih]
theorem totalPack (f : Arc → Nat) (g : Nat → List Arc) (n : Nat) :
    total f (pack g n)=sum (fun i => total f (g i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,addTotal,ih,sum]
def cutEdges (b : Nat) (s : Vertex → Bool) :=
  (edges b).filter (fun e => s e.1 != s e.2)
theorem cutCount (b : Nat) (s : Vertex → Bool) :
    (cutEdges b s).length=capacity b (fun i j => s (i,j)) := by
  let f := fun e : Arc => diff (s e.1) (s e.2)
  have eq (l : List Arc) : (l.filter (fun e => s e.1 != s e.2)).length=total f l := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [List.filter_cons,total]
      by_cases he : s e.1=s e.2 <;> simp [he,ih,f,diff,Nat.add_comm]
  rw [cutEdges,eq,edges,addTotal,totalPack,totalPack]
  have a (i : Nat) : total f (inner b i)=Cut.inside b (fun i j => s (i,j)) i := by
    rw [inner,totalMap]; rfl
  have c (i : Nat) : total f (outer i)=seam (fun i j => s (i,j)) i := by
    rw [outer,totalMap,totalRange]; rfl
  simp only [a,c,capacity]
theorem isolates (b : Nat) (hb : 2≤b) (s : Vertex → Bool)
    (low : (cutEdges b s).length ≤ 4) (x y : Vertex) (hx : valid b x) (hy : valid b y)
    (hne : s x ≠ s y) : ∃ v, valid b v ∧ ∀ z, valid b z → (s z=s v ↔ z=v) := by
  rw [cutCount] at low
  obtain ⟨a,ha⟩ := smallCut _ hb _ low
  let u : Shore := fun i j => s (i,j)
  have unique (v z : Vertex) (hv : valid b v) (hz : valid b z)
      (p : s v≠a) (q : s z≠a) : v=z := by
    have h1 : diff (u v.1 v.2) a=1 := if_neg p
    have h2 : diff (u z.1 z.2) a=1 := if_neg q
    change sum (deviations b u a) b ≤ 1 at ha
    have he (i) : deviations b u a i=sum (fun j => diff (u i j) a) (size (mid b i)) :=
      totalRange _ _
    by_cases hi : v.1=z.1
    · apply Prod.ext hi
      by_cases hj : v.2=z.2
      · exact hj
      have hh := one (deviations b u a) _ b hv.1
      rw [he] at hh
      have hk := hz.2
      rw [← hi] at hk h2
      have h3 := two (fun j => diff (u v.1 j) a) _ _ _ hv.2 hk hj
      dsimp only at h3
      omega
    · have hh := two (deviations b u a) _ _ b hv.1 hz.1 hi
      rw [he,he] at hh
      have h3 := one (fun j => diff (u v.1 j) a) _ _ hv.2
      have h4 := one (fun j => diff (u z.1 j) a) _ _ hz.2
      dsimp only at h3 h4
      omega
  have ex : ∃ v, valid b v ∧ s v≠a := by
    by_cases h : s x=a
    · exact ⟨y,hy,by rw [← h]; exact Ne.symm hne⟩
    · exact ⟨x,hx,h⟩
  obtain ⟨v,hv,p⟩ := ex
  exact ⟨v,hv,fun z hz => ⟨fun h => unique z v hz hv (h ▸ p) p, fun h => congrArg s h⟩⟩
#print axioms isolates
end Layout
