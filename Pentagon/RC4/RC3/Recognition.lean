import Paper
namespace Recognition
open Chain Layout Cut
variable {A : Type}
def pairs (xs : List A) := xs.bind fun a => xs.map fun c => (a,c)
-- The dynamic program below enumerates triples by extending surviving pairs.
def frontier [DecidableEq A] (xs : List A) (check : Nat → A → A → A → Bool) :
    Nat → List (A × A)
  | 0 => pairs xs
  | n+1 =>
    let prev := frontier xs check n
    (pairs xs).filter fun yz => prev.any fun xy => xy.2 == yz.1 && check n xy.1 xy.2 yz.2
theorem pairMem (xs : List A) (a c : A) : (a,c) ∈ pairs xs ↔ a ∈ xs ∧ c ∈ xs := by
  simp [pairs,List.mem_bind]
theorem nextMem [DecidableEq A] (xs : List A) (check : Nat → A → A → A → Bool)
    (n : Nat) (y z : A) : (y,z) ∈ frontier xs check (n+1) ↔
    y ∈ xs ∧ z ∈ xs ∧ ∃ x, (x,y) ∈ frontier xs check n ∧ check n x y z=true := by
  rw [frontier,List.mem_filter,pairMem,List.any_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,⟨x,t⟩,ht,h⟩
    simp at h
    exact ⟨a,b,x,h.1 ▸ ht,h.1 ▸ h.2⟩
  · rintro ⟨a,b,x,h,k⟩
    exact ⟨⟨a,b⟩,(x,y),h,by simp [k]⟩
theorem trace [DecidableEq A] (xs : List A) (check : Nat → A → A → A → Bool)
    (n : Nat) (y z : A) : (y,z) ∈ frontier xs check n ↔
    ∃ f : Nat → A, (∀ i, f i ∈ xs) ∧ f n=y ∧ f (n+1)=z ∧
      ∀ i, i<n → check i (f i) (f (i+1)) (f (i+2))=true := by
  induction n generalizing y z with
  | zero =>
    rw [frontier,pairMem]
    constructor
    · rintro ⟨hy,hz⟩
      exact ⟨fun i => if i=0 then y else z,fun i => by dsimp only; split <;> assumption,rfl,rfl,by simp⟩
    · rintro ⟨f,hf,rfl,rfl,_⟩; exact ⟨hf _,hf _⟩
  | succ n ih =>
    rw [nextMem]
    constructor
    · rintro ⟨_,hz,x,hxy,hc⟩
      obtain ⟨f,hf,rfl,rfl,ht⟩ := (ih _ _).mp hxy
      refine ⟨fun i => if i=n+2 then z else f i,fun i => by dsimp only; split <;> first | assumption | apply hf,
        by simp,by simp,?_⟩
      intro i hi
      by_cases h : i=n
      · subst i; simpa using hc
      · simpa [show i≠n+2 by omega,show i+1≠n+2 by omega,h] using ht i (by omega)
    · rintro ⟨f,hf,rfl,rfl,ht⟩
      exact ⟨hf _,hf _,f n,(ih _ _).mpr ⟨f,hf,rfl,rfl,fun i hi => ht i (by omega)⟩,
        ht n (by omega)⟩
theorem bindLen {B : Type} (xs : List A) (f : A → List B) (n : Nat)
    (h : ∀ x, (f x).length=n) : (xs.bind f).length=xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.bind_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul]; omega
theorem pairBound [DecidableEq A] (xs : List A) (check : Nat → A → A → A → Bool)
    (n : Nat) : (frontier xs check n).length ≤ xs.length*xs.length := by
  have he : (pairs xs).length=xs.length*xs.length :=
    bindLen _ _ _ (fun _ => List.length_map _ _)
  cases n with
  | zero => exact Nat.le_of_eq he
  | succ n => rw [frontier,← he]; exact List.length_filter_le _ _
def words (vs : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => vs.bind fun v => (words vs n).map (v :: ·)
theorem wordCount (vs : List A) (n : Nat) : (words vs n).length=vs.length^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words,Nat.pow_succ,Nat.mul_comm]
    exact bindLen _ _ _ (fun _ => by rw [List.length_map,ih])
theorem wordMem (vs : List A) (l : List A) (n : Nat) : l ∈ words vs n ↔
    l.length=n ∧ ∀ x ∈ l, x ∈ vs := by
  induction n generalizing l with
  | zero => simp [words]; rintro rfl; simp
  | succ n ih =>
    cases l with
    | nil => simp [words,List.mem_bind]
    | cons v l =>
      simp [words,List.mem_bind,ih]
      exact and_left_comm
end Recognition
