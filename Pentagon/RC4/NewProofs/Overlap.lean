import Boundary7
namespace Red
set_option maxHeartbeats 1500000
def inside (A : L) : Mask := fun i => decide (i ∈ A)
def out (A : L) : Mask := fun i => decide (i ∉ A)
def diff (A B : L) := A.filter (out B)
def inter (A B : L) := A.filter (inside B)
@[simp] theorem memD {i : Nat} {A B : L} : i ∈ diff A B ↔ i ∈ A ∧ i ∉ B := by simp [diff,out]
@[simp] theorem memI {i : Nat} {A B : L} : i ∈ inter A B ↔ i ∈ A ∧ i ∈ B := by simp [inter,inside]
theorem splitLen (A B : L) : (diff A B).length + (inter A B).length = A.length := by
  induction A with
  | nil => rfl
  | cons a l ih =>
    unfold diff inter out inside at *
    by_cases ha : a ∈ B <;> simp [ha] at ih ⊢ <;> omega
theorem ndD {A : L} (h : A.Nodup) (B : L) : (diff A B).Nodup :=
  List.Nodup.sublist (List.filter_sublist _) h
theorem ndI {A : L} (h : A.Nodup) (B : L) : (inter A B).Nodup :=
  List.Nodup.sublist (List.filter_sublist _) h
theorem same {A B : L} (h : A.Nodup) (k : B.Nodup) (e : ∀ x, x ∈ A ↔ x ∈ B) :
    A.Perm B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => exact .nil
    | cons b l => have := e b; simp at this
  | cons a l ih =>
    have p := List.perm_cons_erase ((e a).mp (by simp))
    obtain ⟨n,d⟩ := List.nodup_cons.mp h
    obtain ⟨m,f⟩ := List.nodup_cons.mp (p.nodup_iff.mp k)
    apply List.Perm.trans _ p.symm
    apply List.Perm.cons
    apply ih d f
    intro x
    have u := (e x).trans p.mem_iff
    by_cases z : x=a
    · simp [z,n,m]
    · simpa [z] using u
theorem permTot (f : Nat → Nat) {A B : L} (p : A.Perm B) : tot f A = tot f B := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [tot,ih]
  | swap => simp [tot]; omega
  | trans _ _ h k => exact h.trans k
structure Graph where
  nb : Nat → L
  four : ∀ x, (nb x).length ≤ 4
  nd : ∀ x, (nb x).Nodup
  loop : ∀ x, x ∉ nb x
  sym : ∀ x y, y ∈ nb x → x ∈ nb y
structure Block (g : Graph) (A : L) where
  f : Nat → Nat
  image : A = labels.map f
  nd : A.Nodup
  rows : ∀ i ∈ labels, (inter (g.nb (f i)) A).Perm ((adj i).map f)
variable {g : Graph} {A B : L}
theorem size (a : Block g A) : A.length = 24 := by rw [a.image,List.length_map]; rfl
def loss (g : Graph) (A : L) (x : Nat) := 4-(inter (g.nb x) A).length
def cross (g : Graph) (A B : L) (x : Nat) := (diff (inter (g.nb x) A) B).length
def mask (a : Block g A) (B : L) : Mask := out B ∘ a.f
theorem translate (a : Block g A) (B : L) :
    charge (mask a B) + tot (loss g A) (inter A B) =
    6 + tot (cross g A B) (inter A B) := by
  have aux (l : L) (hl : ∀ i ∈ l, i ∈ labels) :
      tot (val (mask a B)) l + tot (loss g A) (inter (l.map a.f) B) =
      tot port l + tot (cross g A B) (inter (l.map a.f) B) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have h := ih fun j hj => hl j (by simp [hj])
      have row := a.rows i (hl i (by simp))
      have he : loss g A (a.f i) = port i := by
        unfold loss port
        rw [row.length_eq,List.length_map]
      have hc : cross g A B (a.f i) = hits (mask a B) i := by
        unfold cross diff hits mask
        rw [(row.filter (out B)).length_eq,List.filter_map,List.length_map]
      unfold inter inside at *
      by_cases e : a.f i ∈ B <;> simp [tot,val,show mask a B i = decide (a.f i ∉ B) from rfl,e,he,hc] <;> omega
  have t := aux labels (fun _ h => h)
  rw [←a.image,data.1] at t
  exact t
theorem cap (g : Graph) (A B : L) (x : Nat) :
    cross g A B x ≤ loss g B x := by
  have h : cross g A B x ≤ (diff (g.nb x) B).length := by
    unfold cross diff inter
    rw [List.filter_filter]
    apply filtMono
    simp [out]; intros; assumption
  have := splitLen (g.nb x) B
  have := g.four x
  unfold loss
  omega
theorem budget (a : Block g A) (b : Block g B) :
    charge (mask a B) + charge (mask b A) ≤ 12 := by
  have p := same (ndI a.nd B) (ndI b.nd A) (by simp [and_comm])
  have h := translate a B
  have k := translate b A
  have m : tot (cross g A B) (inter A B) ≤ tot (loss g B) (inter B A) := by
    rw [←permTot _ p]
    exact totalMono (fun i _ => cap g A B i)
  have n : tot (cross g B A) (inter B A) ≤ tot (loss g A) (inter A B) := by
    rw [permTot _ p]
    exact totalMono (fun i _ => cap g B A i)
  omega
theorem overlap (a : Block g A) (b : Block g B) {x : Nat} (xa : x ∈ A) (xb : x ∈ B) :
    (diff A B).length ≤ 2 ∧ (diff B A).length ≤ 2 := by
  have h := budget a b
  have p := same (ndI a.nd B) (ndI b.nd A) (by simp [and_comm])
  have eq := p.length_eq
  have pos := List.length_pos_of_mem (memI.mpr ⟨xa,xb⟩)
  have e := splitLen A B
  have f := splitLen B A
  rw [size a] at e
  rw [size b] at f
  have d (U V : L) (u : Block g U) : (diff U V).length = (labels.filter (mask u V)).length := by
    unfold diff mask
    exact (congrArg (fun l => (l.filter (out V)).length) u.image).trans (by rw [List.filter_map,List.length_map])
  have := d A B a
  have := d B A b
  by_cases z : charge (mask a B) ≤ 6
  · have t := census _ z; unfold small at t; omega
  · have t := census (mask b A) (by omega); unfold small at t; omega
#print axioms overlap
end Red
