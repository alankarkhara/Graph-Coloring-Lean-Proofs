import Cover
namespace Recognition
open Layout Chain Cut
abbrev Word := List Nat
def value (w : Word) (j : Nat) := w[j]?.getD 0
def window (i : Nat) (a c d : Word) (x : Vertex) :=
  value (if x.1<i then a else if x.1=i then c else d) x.2
def image (f : Nat → Word) (x : Vertex) := value (f (x.1+1)) x.2
def nearCheck (b : Nat) (vs : List Nat) (r : Nat → Nat → Bool)
    (i : Nat) (a c d : Word) :=
  let u := window i a c d
  let arc := fun x y => decide ((x,y) ∈ edges b ∨ (y,x) ∈ edges b)
  (vertices b).all fun x => x.1 != i ||
    (vs.contains (u x) &&
      (vertices b).all (fun y => !arc x y || r (u x) (u y)) &&
      vs.all (fun v => !r (u x) v || (vertices b).any fun y => arc x y && u y == v))
theorem checkOK (b : Nat) (vs : List Nat) (r : Nat → Nat → Bool)
    (i : Nat) (a c d : Word) :
    nearCheck b vs r i a c d=true ↔
    let u := window i a c d
    ∀ x, valid b x → x.1=i → u x ∈ vs ∧ (∀ y, adj b x y → r (u x) (u y)=true) ∧
      ∀ v ∈ vs, r (u x) v=true → ∃ y, adj b x y ∧ u y=v := by
  have vert (x : Vertex) : x ∈ vertices b ↔ valid b x := ⟨listedVertex,enumerated⟩
  simp only [nearCheck,List.all_eq_true,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    List.contains_iff_exists_mem_beq,beq_iff_eq,bne_iff_ne,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not,← exactEdges,vert]
  constructor
  · intro h x hx he
    obtain ⟨⟨⟨y,hy,eq⟩,hr⟩,hv⟩ := (h x hx).resolve_left (by simp [he])
    refine ⟨by simpa [eq] using hy,fun y ha => (hr y ha.2.1).resolve_left (by simp [ha]),?_⟩
    intro v hmem he'
    obtain ⟨y,_,p⟩ := (hv v hmem).resolve_left (by simp [he'])
    exact ⟨y,p⟩
  · intro h x hx
    by_cases he : x.1=i
    · obtain ⟨hm,hr,hv⟩ := h x hx he
      refine Or.inr ⟨⟨⟨_,hm,rfl⟩,?_⟩,?_⟩
      · intro y _
        by_cases ha : adj b x y
        · exact Or.inr (hr y ha)
        · exact Or.inl ha
      · intro v hmem
        cases ht : r (window i a c d x) v
        · exact Or.inl rfl
        · obtain ⟨y,hy,eq⟩ := hv v hmem ht
          exact Or.inr ⟨y,hy.2.1,hy,eq⟩
    · exact Or.inl he
theorem around (f : Nat → Word) (i : Nat) (x : Vertex)
    (h : x.1≤i+1 ∧ i≤x.1+1) :
    window i (f i) (f (i+1)) (f (i+2)) x=image f x := by
  unfold window image
  split
  · rw [show x.1+1=i by omega]
  · split
    · rw [show x.1+1=i+1 by omega]
    · rw [show x.1+1=i+2 by omega]
theorem localCover (b : Nat) (vs : List Nat) (r : Nat → Nat → Bool) (f : Nat → Word) :
    (∀ i, i<b → nearCheck b vs r i (f i) (f (i+1)) (f (i+2))=true) ↔
    cover b vs r (image f) := by
  have near (x y) (h : adj b x y) :
      window x.1 (f x.1) (f (x.1+1)) (f (x.1+2)) y=image f y :=
    around _ _ _ (by have := Chain.step (coarse h); unfold Chain.near at this; omega)
  simp only [checkOK]
  constructor
  · intro h
    refine ⟨fun x hx => ?_,fun x y he => ?_,fun x hx v hv e => ?_⟩
    · simpa only [around f x.1 x (by omega)] using (h x.1 hx.1 x hx rfl).1
    · simpa only [around f x.1 x (by omega),near x y he] using
        (h x.1 he.1.1 x he.1 rfl).2.1 y he
    · obtain ⟨y,hy,eq⟩ := (h x.1 hx.1 x hx rfl).2.2 v hv
        (by rw [around f x.1 x (by omega)]; exact e)
      exact ⟨y,hy,by rw [near x y hy] at eq; exact eq⟩
  · rintro ⟨hm,he,hv⟩ _ _ x hx rfl
    rw [around f x.1 x (by omega)]
    refine ⟨hm x hx,fun y hy => ?_,?_⟩
    · rw [near x y hy]; exact he x y hy
    · intro v h e
      obtain ⟨y,hy,eq⟩ := hv x hx v h e
      exact ⟨y,hy,by rw [near x y hy]; exact eq⟩
def accept (b : Nat) (vs : List Nat) (r : Nat → Nat → Bool) :=
  !(frontier (words vs 30) (nearCheck b vs r) b).isEmpty
theorem decideIso (b : Nat) (hb : 2≤b) (vs : List Nat) (r : Nat → Nat → Bool)
    (hd : vs.Nodup) (hn : vs.length=(vertices b).length) (hc : targetConnected vs r) :
    accept b vs r=true ↔ ∃ f, iso b vs r f := by
  unfold accept
  constructor
  · intro h
    have ex : ∃ y z, (y,z) ∈ frontier (words vs 30) (nearCheck b vs r) b := by
      cases he : frontier (words vs 30) (nearCheck b vs r) b with
      | nil => simp [he] at h
      | cons p l => exact ⟨p.1,p.2,by simp⟩
    obtain ⟨y,z,hz⟩ := ex
    obtain ⟨f,_,_,_,hs⟩ := (trace _ _ _ _ _).mp hz
    exact ⟨image f,(covering _ hb _ r hd hn hc _).mp ((localCover _ _ _ _).mp hs)⟩
  · rintro ⟨f,hf⟩
    have h0 : valid b (0,0) := ⟨by change 0<b; omega,by simp [mid,size]⟩
    let val := fun (i j : Nat) => if i<b ∧ j<size (mid b i) then f (i,j) else f (0,0)
    let a := fun k : Nat => (List.range 30).map (val (k-1))
    have he (x : Vertex) (hx : valid b x) : image a x=f x := by
      have hi := hx.1
      have hj := hx.2
      have hj' : x.2<30 := by unfold size at hj; split at hj <;> omega
      simp [image,a,value,List.getElem?_eq_getElem,hj',val,hi,hj]
    have ha (k : Nat) : a k ∈ words vs 30 := by
      refine (wordMem _ _ _).mpr ⟨by simp [a],?_⟩
      intro v hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      simp only [val]
      split
      · rename_i h; exact hf.1 _ ⟨h.1,h.2⟩
      · exact hf.1 _ h0
    have cov : cover b vs r (image a) := by
      obtain ⟨map,edge,lift⟩ := (covering _ hb _ r hd hn hc f).mpr hf
      refine ⟨fun x hx => by rw [he _ hx]; exact map x hx,?_,?_⟩
      · intro x y h; rw [he x h.1,he y h.2.1]; exact edge x y h
      · intro x hx v hv h
        rw [he x hx] at h
        obtain ⟨y,hy,eq⟩ := lift x hx v hv h
        exact ⟨y,hy,by rw [he y hy.2.1,eq]⟩
    have ht := (trace (words vs 30) (nearCheck b vs r) b (a b) (a (b+1))).mpr
      ⟨a,ha,rfl,rfl,(localCover _ _ _ _).mpr cov⟩
    cases eq : frontier (words vs 30) (nearCheck b vs r) b <;> simp_all only [List.not_mem_nil]
    rfl
-- Number of candidate comparisons before short-circuiting.
def comparisons (xs : List Word) (test : Nat → Word → Word → Word → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => comparisons xs test i + (pairs xs).length * (frontier xs test i).length
theorem budget (b : Nat) (vs : List Nat) (r : Nat → Nat → Bool) :
    comparisons (words vs 30) (nearCheck b vs r) b ≤
    b * ((vs.length^30 * vs.length^30)*(vs.length^30 * vs.length^30)) := by
  let test := nearCheck b vs r
  have bound (n : Nat) :
      comparisons (words vs 30) test n ≤ n*((vs.length^30 * vs.length^30)*(vs.length^30 * vs.length^30)) := by
    induction n with
    | zero => simp [comparisons]
    | succ n ih =>
      rw [comparisons,Nat.succ_mul]
      apply Nat.add_le_add ih
      have eq : (pairs (words vs 30)).length=(words vs 30).length*(words vs 30).length :=
        bindLen _ _ _ (fun _ => List.length_map _ _)
      rw [← wordCount vs 30,eq]
      exact Nat.mul_le_mul_left _ (pairBound _ _ _)
  exact bound _
#print axioms decideIso
#print axioms budget
end Recognition
