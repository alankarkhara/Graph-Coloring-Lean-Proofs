import Palette
namespace Merge
open Classical
structure State where
 name : Nat → Nat
 reps : List Nat
def start (n : Nat) : State := ⟨fun i => i%n,List.range n⟩
def tint (a : Nat) : Fin 3 := ⟨a%3,by omega⟩
def Valid (s : State) :=
 s.reps.Nodup ∧ (∀ x, x ∈ s.reps ↔ ∃ i, s.name i = x) ∧
 ∀ i, tint (s.name i) = tint i
def edge (s : State) (x y : Nat) :=
 ∃ i j, (j = i+1 ∨ j = i+2) ∧
 ((s.name i = x ∧ s.name j = y) ∨ (s.name i = y ∧ s.name j = x))
def rule (s : State) (a b : Nat) :=
 a ≠ b ∧ ∃ x y, edge s x y ∧ edge s a x ∧ edge s a y ∧ edge s b x ∧ edge s b y
def join (s : State) (a b : Nat) : State :=
 ⟨fun i => if s.name i = a then b else s.name i,s.reps.erase a⟩
def done (s : State) := ∀ a b, ¬ rule s a b
inductive Run : State → Nat → State → Prop where
 | stop {s} : done s → Run s 0 s
 | step {s a b n t} : rule s a b → Run (join s a b) n t → Run s (n+1) t
variable {s : State}
theorem init (q : Nat) (h : 0 < q) : Valid (start (12*q)) := by
 refine ⟨List.nodup_range _,?_,?_⟩
 · intro x; simp only [start,List.mem_range]
   exact ⟨fun t => ⟨x,Nat.mod_eq_of_lt t⟩,by
     rintro ⟨i,rfl⟩; exact Nat.mod_lt _ (by omega)⟩
 intro i; apply Fin.ext
 exact Nat.mod_mod_of_dvd _ (show 3 ∣ 12*q from ⟨4*q,by omega⟩)
theorem ends (h : Valid s) {x y} (e : edge s x y) :
 x ∈ s.reps ∧ y ∈ s.reps ∧ tint x ≠ tint y := by
 obtain ⟨i,j,t,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := e
 all_goals
   refine ⟨(h.2.1 _).mpr ⟨_,rfl⟩,(h.2.1 _).mpr ⟨_,rfl⟩,?_⟩
   rw [h.2.2,h.2.2];intro k;have := congrArg Fin.val k;dsimp [tint] at this;omega
theorem shrink (h : Valid s) {a b} (e : rule s a b) :
 Valid (join s a b) ∧ (join s a b).reps.length + 1 = s.reps.length := by
 obtain ⟨ne,x,y,xy,ax,ay,bx,by'⟩ := e
 have aa := (ends h ax).1
 have bb := (ends h bx).1
 have same := Palette.forced (tint x) (tint y) (tint a) (tint b)
    (ends h xy).2.2 (ends h ax).2.2 (ends h ay).2.2 (ends h bx).2.2 (ends h by').2.2
 constructor
 · refine ⟨h.1.erase _,?_,?_⟩
   · intro z
     change z ∈ s.reps.erase a ↔ ∃ i, (if s.name i = a then b else s.name i) = z
     constructor
     · intro mem
       have za : z ≠ a := fun k => h.1.not_mem_erase (k ▸ mem)
       obtain ⟨i,t⟩ := (h.2.1 _).mp (List.mem_of_mem_erase mem)
       exact ⟨i,by simp [t,za]⟩
     rintro ⟨i,t⟩; split at t
     · subst z; exact (List.mem_erase_of_ne ne.symm).mpr bb
     subst z; exact (List.mem_erase_of_ne (by assumption)).mpr ((h.2.1 _).mpr ⟨i,rfl⟩)
   intro i; dsimp only [join]; split
   · rename_i k; rw [← same,← k,h.2.2]
   exact h.2.2 _
 dsimp only [join]; rw [List.length_erase_of_mem aa]
 cases t : s.reps with
 | nil => simp [t] at aa
 | cons => simp
theorem termination (s : State) (h : Valid s) : ∃ n t, Run s n t := by
 by_cases z : done s
 · exact ⟨0,s,.stop z⟩
 obtain ⟨a,b,r⟩ : ∃ a b, rule s a b := Classical.byContradiction fun no =>
   z (fun a b r => no ⟨a,b,r⟩)
 have st := shrink h r
 obtain ⟨n,t,g⟩ := termination (join s a b) st.1
 exact ⟨_,_,.step r g⟩
termination_by s.reps.length
decreasing_by omega
theorem finalState {n t} (run : Run s n t) (h : Valid s) :
 Valid t ∧ done t ∧ n+t.reps.length = s.reps.length := by
 induction run with
 | stop d => exact ⟨h,d,by omega⟩
 | step r _ ih =>
   obtain ⟨k,len⟩ := shrink h r
   obtain ⟨v,z,eq⟩ := ih k
   exact ⟨v,z,by omega⟩
theorem triangle (h : Valid s) (z : done s) :
 s.reps.length = 3 ∧ ∀ x y, x ∈ s.reps → y ∈ s.reps → x ≠ y → edge s x y := by
 have e1 (i) : edge s (s.name i) (s.name (i+1)) := ⟨i,_,.inl rfl,.inl ⟨rfl,rfl⟩⟩
 have e2 (i) : edge s (s.name i) (s.name (i+2)) := ⟨i,_,.inr rfl,.inl ⟨rfl,rfl⟩⟩
 have rev {a b} (e : edge s a b) : edge s b a := by
   obtain ⟨i,j,t,k⟩ := e;exact ⟨i,j,t,k.symm⟩
 have per (i) : s.name i = s.name (i+3) :=
   Classical.byContradiction fun ne => z _ _ ⟨ne,_,_,e1 (i+1),e1 i,e2 i,rev (e2 (i+1)),rev (e1 (i+2))⟩
 have three (i) : s.name i = s.name 0 ∨ s.name i = s.name 1 ∨ s.name i = s.name 2 := by
   induction i using Nat.strongRecOn with
   | ind i ih =>
     by_cases a : 3 ≤ i
     · rw [show s.name i = s.name (i-3) by simpa [Nat.sub_add_cancel a] using (per (i-3)).symm]
       exact ih _ (by omega)
     rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp
 have three' (x) (m : x ∈ s.reps) : x = s.name 0 ∨ x = s.name 1 ∨ x = s.name 2 := by
   obtain ⟨i,rfl⟩ := (h.2.1 _).mp m; exact three i
 have ne {x y} (e : edge s x y) : x ≠ y := fun k => (ends h e).2.2 (congrArg tint k)
 have a := ne (e1 0);have b := ne (e2 0);have c := ne (e1 1)
 constructor
 · let l := s.reps.erase (s.name 0)
   let m := l.erase (s.name 1)
   have l1 : s.name 1 ∈ l := (List.mem_erase_of_ne a.symm).mpr (ends h (e1 0)).2.1
   have m2 : s.name 2 ∈ m := (List.mem_erase_of_ne c.symm).mpr
     ((List.mem_erase_of_ne b.symm).mpr (ends h (e2 0)).2.1)
   have nil : m.erase (s.name 2) = [] := by
     cases eq : m.erase (s.name 2) with
     | nil => rfl
     | cons x xs =>
       have w : x ∈ m.erase (s.name 2) := by simp [eq]
       have u : x ∈ m := List.mem_of_mem_erase w
       have v : x ∈ l := List.mem_of_mem_erase u
       rcases three' x (List.mem_of_mem_erase v) with rfl|rfl|rfl
       · exact False.elim (h.1.not_mem_erase v)
       · exact False.elim ((h.1.erase _).not_mem_erase u)
       exact False.elim (((h.1.erase _).erase _).not_mem_erase w)
   have len {x : Nat} {xs : List Nat} (hx : x ∈ xs) : (xs.erase x).length + 1 = xs.length := by
     rw [List.length_erase_of_mem hx]; cases xs with
     | nil => simp at hx
     | cons => simp
   have f : l.length + 1 = s.reps.length := len (ends h (e1 0)).1
   have g : m.length + 1 = l.length := len l1
   have k := len m2;rw [nil,List.length_nil] at k; omega
 intro x y mx my diff
 rcases three' x mx with rfl|rfl|rfl <;> rcases three' y my with rfl|rfl|rfl
 all_goals first | contradiction | exact e1 0 | exact e1 1 | exact e2 0 | exact rev (e1 0) | exact rev (e1 1) | exact rev (e2 0)
-- A root leaf has no remaining full three-color domain after pinning
-- the edge, and the residual test has a witness extending the pins.
def RootLeaf (s : State) :=
 ∀ a b, edge s a b →
   (∀ x, x ∈ s.reps → x ≠ a → x ≠ b → edge s x a ∨ edge s x b) ∧
   ∃ f : Nat → Fin 3, f a = 0 ∧ f b = 1 ∧ ∀ x y, edge s x y → f x ≠ f y
theorem solve (q : Nat) (hq : 0 < q) {n t} (run : Run (start (12*q)) n t) :
 n = 12*q-3 ∧ t.reps.length = 3 ∧ RootLeaf t := by
 obtain ⟨h,z,k⟩ := finalState run (init q hq)
 obtain ⟨m,all⟩ := triangle h z
 simp only [start,List.length_range] at k
 refine ⟨by omega,m,?_⟩
 intro a b ab
 refine ⟨fun x hx xa _ => .inl (all _ _ hx (ends h ab).1 xa),
   fun x => if tint x = tint a then 0 else if tint x = tint b then 1 else 2,by simp,
   by simp [(ends h ab).2.2.symm],?_⟩
 have inject : ∀ a b x y : Fin 3, a ≠ b →
   (if x = a then (0 : Fin 3) else if x = b then 1 else 2) =
   (if y = a then (0 : Fin 3) else if y = b then 1 else 2) → x = y := by decide
 intro x y e eq
 exact (ends h e).2.2 (inject _ _ _ _ (ends h ab).2.2 eq)
#print axioms termination
#print axioms triangle
#print axioms solve
end Merge
