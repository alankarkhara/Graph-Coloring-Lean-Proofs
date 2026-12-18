import Std
namespace EdgeAudit
theorem pairs {α : Type} [DecidableEq α] (f : α → α) (inv : ∀ x, f (f x) = x)
    (l : List α) (nd : l.Nodup) (closed : ∀ x ∈ l, f x ∈ l ∧ f x ≠ x) :
    ∃ s : List α, s.Nodup ∧ 2*s.length=l.length ∧
      (∀ x ∈ s, f x ∉ s) ∧ ∀ x, x ∈ l ↔ x ∈ s ∨ f x ∈ s := by
  match l with
  | [] => exact ⟨[],by simp⟩
  | a::b =>
    obtain ⟨na,nb⟩ := List.nodup_cons.mp nd
    obtain ⟨m,h⟩ := closed a (by simp)
    have mb := (List.mem_cons.mp m).resolve_left h
    have len := List.length_erase_of_mem mb
    have ex (x : α) : x ∈ b.erase (f a) ↔ x ∈ a::b ∧ x ≠ a ∧ x ≠ f a := by
      by_cases e : x = f a
      · subst x; simp [nb.not_mem_erase]
      rw [List.mem_erase_of_ne e,List.mem_cons]
      by_cases k : x = a
      · subst x; simp [na]
      simp [k,e]
    have cl : ∀ x ∈ b.erase (f a), f x ∈ b.erase (f a) ∧ f x ≠ x := by
      intro x hx
      obtain ⟨u,v,w⟩ := (ex x).mp hx
      refine ⟨(ex _).mpr ⟨(closed x u).1,?_,?_⟩,(closed x u).2⟩
      · intro e; apply w; rw [← e,inv]
      · intro e; apply v; simpa only [inv] using congrArg f e
    obtain ⟨s,d,k,r,p⟩ := pairs f inv (b.erase (f a)) (nb.erase _) cl
    have sub (x) (hx : x ∈ s) := (ex x).mp ((p x).mpr (.inl hx))
    refine ⟨a::s,List.nodup_cons.mpr ⟨fun z => (sub a z).2.1 rfl,d⟩,?_,?_,?_⟩
    · have pos := List.length_pos_of_mem mb
      simp; omega
    · intro x hx
      rcases List.mem_cons.mp hx with e|e
      · subst x; exact fun z => (List.mem_cons.mp z).elim h (fun q => (sub _ q).2.2 rfl)
      · exact fun z => (List.mem_cons.mp z).elim
          (fun q => (sub x e).2.2 (by rw [← q,inv])) (r x e)
    · intro x
      have eq : f x = a ↔ x = f a := ⟨fun e => by rw [← e,inv],fun e => by rw [e,inv]⟩
      rw [List.mem_cons (l:=s),List.mem_cons (l:=s),eq]
      have z := p x
      rw [ex] at z
      by_cases u : x = a
      · subst x; simp
      by_cases v : x = f a
      · subst x; simp [m]
      simpa [u,v] using z
termination_by l.length
end EdgeAudit
