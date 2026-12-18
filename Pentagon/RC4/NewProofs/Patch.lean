import Std
namespace Grid
set_option maxHeartbeats 2500000
abbrev C := Fin 3
def third (a b : C) : C := if a≠0 ∧ b≠0 then 0 else if a≠1 ∧ b≠1 then 1 else 2
theorem avoid (a b : C) : third a b ≠ a ∧ third a b ≠ b := by
  unfold third
  split
  · rename_i h; exact ⟨Ne.symm h.1,Ne.symm h.2⟩
  split
  · rename_i h; exact ⟨Ne.symm h.1,Ne.symm h.2⟩
  unfold C at *; constructor <;> intro eq <;> omega
structure Pattern where
  a : C
  b : C
  c : C
  d : C
  e : C
  cycle : a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ e ∧ e ≠ a
structure Paint where
  even : Nat → Nat → C
  odd : Nat → Nat → C
  sub : Nat → Nat → C
structure Proper (t : Nat) (f : Paint) : Prop where
  horiz : ∀ i r, i<3*t+2 → r≤6*t → f.odd i r ≠ f.even i r ∧ f.odd i r ≠ f.even (i+1) r
  vert : ∀ i r, i≤3*t+2 → r<6*t → f.even i r ≠ f.even i (r+1)
  split : ∀ i r, i<3*t+2 → r<6*t → f.sub i r ≠ f.odd i r ∧ f.sub i r ≠ f.odd i (r+1)
variable (f : Paint) (p : Pattern) (x y : Nat)
def E (i r : Nat) : C :=
  if i=x ∨ i=x+1 then
    if r=y then p.a else if r=y+1 then p.e else
    if r+1=y then third p.a (f.even i (r-1)) else
    if r=y+2 then third p.e (f.even i (r+1)) else f.even i r
  else f.even i r
def O (i r : Nat) : C :=
  if i=x ∧ r=y then p.b else if i=x ∧ r=y+1 then p.d else
  if x≤i+1 ∧ i≤x+1 ∧ y≤r+1 ∧ r≤y+2 then third (E f p x y i r) (E f p x y (i+1) r)
  else f.odd i r
def D (i r : Nat) : C :=
  if i=x ∧ r=y then p.c else
  if x≤i+1 ∧ i≤x+1 ∧ y≤r+2 ∧ r≤y+2 then third (O f p x y i r) (O f p x y i (r+1))
  else f.sub i r
def patch := Paint.mk (E f p x y) (O f p x y) (D f p x y)
def sees (g : Paint) (u v : Nat) (q : Pattern) :=
  g.even u v = q.a ∧ g.odd u v = q.b ∧ g.sub u v = q.c ∧
  g.odd u (v+1) = q.d ∧ g.even u (v+1) = q.e
theorem realized : sees (patch f p x y) x y p := by simp [sees,patch,E,O,D]
theorem Eout (i r : Nat) (h : ¬((i=x ∨ i=x+1) ∧ y≤r+1 ∧ r≤y+2)) :
    E f p x y i r = f.even i r := by unfold E; repeat' first | rfl | split | omega
theorem Oout (i r : Nat) (h : ¬(x≤i+1 ∧ i≤x+1 ∧ y≤r+1 ∧ r≤y+2)) :
    O f p x y i r = f.odd i r := by unfold O; repeat' first | rfl | split | omega
theorem Dout (i r : Nat) (h : ¬(x≤i+1 ∧ i≤x+1 ∧ y≤r+2 ∧ r≤y+2)) :
    D f p x y i r = f.sub i r := by unfold D; repeat' first | rfl | split | omega
variable {t : Nat}
theorem vertical (hf : Proper t f) (_hy : 2 ≤ y) (i r : Nat) (hi : i≤3*t+2) (hr : r<6*t) :
    E f p x y i r ≠ E f p x y i (r+1) := by
  by_cases h : i=x ∨ i=x+1
  · have a := p.cycle.2.2.2.2
    have b := avoid p.a (f.even i (r-1))
    have c := avoid p.e (f.even i (r+1))
    have d := avoid p.a (f.even i r)
    have e := avoid p.e (f.even i (r+1+1))
    have k := hf.vert i r hi hr
    simp only [E,if_pos h,Nat.add_sub_cancel]
    repeat' first | assumption | exact Ne.symm a | exact b.1 | exact c.2 | exact Ne.symm d.2 | exact Ne.symm e.1 | split | omega
  · simpa [E,h] using hf.vert i r hi hr
theorem patched (hf : Proper t f) (hy : 2 ≤ y) : Proper t (patch f p x y) := by
  obtain ⟨ab,bc,cd,de,_ea⟩ := p.cycle
  constructor
  · intro i r hi hr
    change O f p x y i r ≠ E f p x y i r ∧ O f p x y i r ≠ E f p x y (i+1) r
    unfold O
    split
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      simp [E,Ne.symm ab]
    split
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      simp [E,de]
    split
    · exact avoid _ _
    · rw [Eout f p x y i r (by omega),Eout f p x y (i+1) r (by omega)]
      exact hf.horiz i r hi hr
  · exact vertical f p x y hf hy
  · intro i r hi hr
    change D f p x y i r ≠ O f p x y i r ∧ D f p x y i r ≠ O f p x y i (r+1)
    unfold D
    split
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      simp [O,Ne.symm bc,cd]
    split
    · exact avoid _ _
    · rw [Oout f p x y i r (by omega),Oout f p x y i (r+1) (by omega)]
      exact hf.split i r hi hr
end Grid
