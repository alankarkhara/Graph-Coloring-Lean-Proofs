import Uniform
namespace Grid.Cut
open Node V
variable {t : Nat} {b : Node → Bool} {c : Edges}
def Sub : Node → Bool
| base (.s _ _) => true
| _ => false
theorem dropSubs (t : Nat) (l s : List Node) (nd : (l++s).Nodup)
    (subs : ∀ x ∈ l, Sub x=true) (grid : ∀ x ∈ s, ∃ v, x=base v) :
    inside t (l++s) ≤ min 2 s.length*l.length + inside t s := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨_,d⟩ := List.nodup_cons.mp nd
    have rest := fun x hx => subs x (List.mem_cons_of_mem _ hx)
    have q := ih d rest
    have z : ∃ i r, a=base (.s i r) := by
      have u := subs a (by simp)
      cases a with
      | box => contradiction
      | base v => cases v <;> simp [Sub] at *
    obtain ⟨i,r,rfl⟩ := z
    have h : ∀ x ∈ neighbors t (base (.s i r)) (l++s), x ∈ [base (.o i r),base (.o i (r+1))] := by
      intro x hx
      obtain ⟨u,k⟩ := List.mem_filter.mp hx
      have e := yes (of_decide_eq_true k)
      rcases List.mem_append.mp u with m|m
      · have a := rest x m
        cases x with
        | box => contradiction
        | base v => cases v <;> simp [Sub,WN,wire,edge] at a e
      obtain ⟨v,rfl⟩ := grid x m
      cases v <;> simp [WN,wire,edge] at e ⊢ <;> omega
    have bound := subsetSize (l:=neighbors t (base (.s i r)) (l++s)) (d.sublist (List.filter_sublist _)) h
    rw [nlen] at bound
    simp only [List.length_cons,List.length_nil] at bound
    have bnd := subsetSize (l:=neighbors t (base (.s i r)) (l++s)) (m:=s) (d.sublist (List.filter_sublist _)) (by
      intro x hx
      rcases List.mem_append.mp (List.mem_filter.mp hx).1 with u|u
      · have a := rest x u
        have e := h x hx
        simp at e; rcases e with rfl|rfl <;> contradiction
      exact u)
    rw [nlen] at bnd
    rw [List.cons_append,inside,List.length_cons,Nat.mul_succ]; omega
theorem noFlip (ht : 0<t) (h : Covers t b c) (small : c.length≤4)
    (v : Bool) (noBox : ∀ i, i<bc t → ∀ a, a<24 → b (box i a)=v)
    (S : List (Nat × Nat)) (d : S.Nodup) (size : S.length≤4)
    (m : ∀ r x, (r,x) ∈ S ↔ Exceptional t b v r x) :
    (shore t b (!v)).length ≤ 1 := by
  have g := geometry t ht
  let l := (shore t b (!v)).filter Sub
  let s := S.map original
  have mem : ∀ x, x ∈ shore t b (!v) ↔ liveN t x ∧ b x=(!v) := by simp [shore,g.complete]
  have sm (x : Node) : x ∈ s ↔ (liveN t x ∧ b x=(!v)) ∧ Sub x=false := by
    constructor
    · intro hx
      obtain ⟨⟨r,y⟩,p,rfl⟩ := List.mem_map.mp hx
      obtain ⟨u,w,k⟩ := (m r y).mp p
      refine ⟨⟨originalLive u w,?_⟩,?_⟩
      · change b (original (r,y)) ≠ v at k
        cases v <;> cases q : b (original (r,y)) <;> simp_all
      · simp [original,hor]; split <;> rfl
    rintro ⟨⟨u,w⟩,k⟩
    have ne : b x ≠ v := by rw [w]; simp
    apply List.mem_map.mpr
    cases x with
    | box i a => exact False.elim (ne (noBox i u.1 a u.2))
    | base a =>
      cases a with
      | s => contradiction
      | e i r =>
        have eq : hor r (2*i)=V.e i r := by simp [hor]
        exact ⟨(r,2*i),(m _ _).mpr ⟨u.2,by have := u.1; omega,by simpa [bit,eq] using ne⟩,by simp [original,eq]⟩
      | o i r =>
        have eq : hor r (2*i+1)=V.o i r := by unfold hor; rw [if_neg (by omega),show (2*i+1)/2=i by omega]
        exact ⟨(r,2*i+1),(m _ _).mpr ⟨u.2,by have := u.1; omega,by simpa [bit,eq] using ne⟩,by simp [original,eq]⟩
  have sd : s.Nodup := ndImage S original d (by
    rintro ⟨r,x⟩ _ ⟨a,y⟩ _ e
    simp [original,horizEq] at e
    exact Prod.ext e.2 e.1)
  have ld : (shore t b (!v)).Nodup := g.nodup.sublist (List.filter_sublist _)
  have nd : (l++s).Nodup := by
    refine List.pairwise_append.mpr ⟨ld.sublist (List.filter_sublist _),sd,?_⟩
    rintro x hx y hy rfl
    have a := (List.mem_filter.mp hx).2
    rw [(sm x).mp hy |>.2] at a; contradiction
  have all : ∀ x, x ∈ l++s ↔ liveN t x ∧ b x=(!v) := by
    intro x
    rw [List.mem_append,sm]
    rw [List.mem_filter,mem]
    cases Sub x <;> simp
  have p := boundary g h (!v) _ nd all
  have q := dropSubs t l s nd (fun _ hx => (List.mem_filter.mp hx).2) (by
    intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,rfl⟩)
  have a := forest g s sd (fun x hx => ((sm x).mp hx).1.1) (by simpa [s] using size)
  have z := subsetSize (m:=l++s) ld (fun x hx => (all x).mpr ((mem x).mp hx))
  have w := excludeSmall ht h small (!v)
  rw [List.length_append] at p z
  by_cases empty : s=[]
  · rw [empty,List.append_nil] at p
    have j := isolated t l (by
      intro x hx
      have k : Sub x=true := (List.mem_filter.mp hx).2
      cases x with
      | box => contradiction
      | base u => cases u <;> simp [Sub] at *)
    rw [empty,List.length_nil] at z
    omega
  have pos : 0<s.length := List.length_pos.mpr empty
  by_cases low : s.length=1
  · rw [low,show min 2 1=1 by decide, Nat.one_mul] at q; omega
  rw [Nat.min_eq_left (by omega : 2≤s.length)] at q
  omega
#print axioms noFlip
end Grid.Cut
