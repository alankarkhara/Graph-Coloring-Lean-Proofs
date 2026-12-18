import Complete
import Extra
namespace Census
open Chain Boundary
def path : List Nat → Prop
 | [] => True
 | x::xs => x<3 ∧ xs.head? ≠ some x ∧ path xs
theorem allWords (n : Nat) (w : List Nat) :
    w ∈ words n ↔ w.length = n ∧ path w := by
  induction n generalizing w with
  | zero => cases w <;> simp [words,path]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons x xs =>
      simp only [words,List.mem_bind,List.mem_map,List.mem_filter,List.cons.injEq]
      have tri : x ∈ [0,1,2] ↔ x<3 := by simp; omega
      constructor
      · rintro ⟨a,h,y,⟨h1,h2⟩,rfl,rfl⟩
        obtain ⟨l,p⟩ := (ih y).mp h1
        simp [path,l,p,tri.mp h,show y.head? ≠ some a by simpa using h2]
      · rintro ⟨l,h⟩
        rw [path] at h
        exact ⟨x,tri.mpr h.1,xs,⟨(ih xs).mpr ⟨by simpa using l,h.2.2⟩,
          by simpa using h.2.1⟩,rfl,rfl⟩
theorem normalWords (w : Word) :
    w ∈ normal ↔ (w.length=6 ∧ path w) ∧ w.take 2 = [0,1] := by
  simp [normal,allWords]
theorem contextSpec (r : Nat) (w : Word × Word) :
    w ∈ contexts r ↔
      w.1 ∈ (if r=0 then [[]] else normal) ∧
      w.2 ∈ (if r=2 then [[]] else if r=0 then normal else if r=1 then ws else [[]]) := by
  obtain ⟨x,y⟩ := w
  match r with
  | 0 => simp [contexts,pairs]; exact and_comm
  | 1 => simp [contexts,pairs,ws]
  | n+2 =>
    simp [contexts,pairs]
    constructor
    · rintro ⟨a,h,rfl,e⟩; exact ⟨h,e⟩
    · exact fun ⟨h,e⟩ => ⟨x,h,rfl,e⟩
theorem minimum (f : α → Nat) (xs : List α) (a : Nat) :
    let n := xs.foldl (fun z x => min z (f x)) a
    n ≤ a ∧ (∀ x ∈ xs, n ≤ f x) ∧ (n=a ∨ ∃ x ∈ xs, n=f x) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    dsimp only [List.foldl]
    obtain ⟨le,h,att⟩ := ih (min a (f x))
    refine ⟨by omega,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · omega
      · exact h y hy
    · rcases att with e|⟨y,hy,eq⟩
      · by_cases hx : a ≤ f x
        · left; omega
        · exact Or.inr ⟨x,by simp,by omega⟩
      · exact Or.inr ⟨y,by simp [hy],eq⟩
#print axioms allWords
#print axioms minimum
end Census
