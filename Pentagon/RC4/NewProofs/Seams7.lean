import GlobalBounds
import Transport
namespace Grid.Seams
open Node V
set_option maxHeartbeats 4000000
def Bridge (t i a d : Nat) :=
  (d=a+1 ∧ ∃ m, live t m ∧ edge (site t i a) m ∧ edge m (site t i d)) ∨
  (d=a+2 ∧ edge (site t i a) (site t i d)) ∨
  (d=a+3 ∧ site t i a=site t i d)
def Coherent (t i : Nat) (r : Nat → Int) :=
  ∀ a d, d<6 → Bridge t i a d → (r a-r d)%3=0
theorem edgeRev {x y : V} (h : edge x y) : edge y x := by
  cases x <;> cases y <;> simp [edge] at * <;> omega
theorem interior {t i : Nat} (hi : i<ic t) (r : Nat → Int) (h : Coherent t i r)
    (a : Nat) (ha : a<6) : (r a-r 0)%3=0 := by
  obtain ⟨u,v⟩ := Cut.stripBounds (a:=5) hi (by decide)
  simp [Cut.targetRow] at v
  have j := h 0 3 (by decide) (.inr (.inr ⟨rfl,by simp [site,hi]⟩))
  have k := h 1 4 (by decide) (.inr (.inr ⟨rfl,by simp [site,hi]⟩))
  have l := h 2 5 (by decide) (.inr (.inr ⟨rfl,by simp [site,hi]⟩))
  have m := h 0 1 (by decide) (.inl ⟨rfl,.o (i/(2*t)) (3*(i%(2*t))+1),
    ⟨u,by omega⟩,by simp [site,hi,edge],by simp [site,hi,edge]⟩)
  have n := h 1 2 (by decide) (.inl ⟨rfl,.o (i/(2*t)) (3*(i%(2*t))+2),
    ⟨u,by omega⟩,by simp [site,hi,edge],by simp [site,hi,edge]⟩)
  have cases6 : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases cases6 with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
theorem consecutive {t z a d : Nat} (rev : Bool) (hz : z≤2*t)
    (ha : a<6) (hd : d<6) (step : ind z d=ind z a+1) (pos : 0<6*z+ind z a) :
    edge (point t rev (6*z+ind z a)) (point t rev (6*z+ind z d)) := by
  have u := (ports z a ha).2.1
  have w := (ports z d hd).2.1
  unfold point
  by_cases h : z≤t
  · rw [if_pos (show 6*z+ind z a<6*t+6 by omega),if_pos (show 6*z+ind z d<6*t+6 by omega)]
    cases rev <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      unfold hor <;> split <;> split <;> simp [edge] <;> omega
  rw [if_neg (show ¬6*z+ind z a<6*t+6 by omega),if_neg (show ¬6*z+ind z d<6*t+6 by omega)]
  cases rev <;> simp [edge] <;> omega
theorem outer {t i : Nat} (hi : i<bc t) (ho : ¬i<ic t) (r : Nat → Int)
    (h : Coherent t i r) (a : Nat) (ha : a<6) : (r a-r 0)%3=0 := by
  let k := i-ic t
  let z := side t k
  have hk : k<4*t+2 := by change i-ic t<4*t+2; unfold bc at hi; omega
  have hz : z≤2*t := by change side t k≤2*t; unfold side; split <;> omega
  have adjacent (x y : Nat) (hx : x<6) (hy : y<6) (p : ind z y=ind z x+1)
      (q : 0<6*z+ind z x) : edge (site t i x) (site t i y) := by
    rw [site,if_neg ho,site,if_neg ho,(encodeRim t k x hk hx).2.2,(encodeRim t k y hk hy).2.2]
    exact consecutive _ hz hx hy p q
  have cases6 : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  by_cases zero : z=0
  · have eq : site t i 0=site t i 3 := by
      have s0 : side t (i-ic t)=0 := zero
      simp [site,ho,rimEnd,s0,doubled]
    have A := adjacent 3 5 (by decide) (by decide) (by rw [zero]; decide) (by rw [zero]; decide)
    have B := adjacent 5 1 (by decide) (by decide) (by rw [zero]; decide) (by rw [zero]; decide)
    have C := adjacent 1 4 (by decide) (by decide) (by rw [zero]; decide) (by rw [zero]; decide)
    have D := adjacent 4 2 (by decide) (by decide) (by rw [zero]; decide) (by rw [zero]; decide)
    have := h 0 3 (by decide) (.inr (.inr ⟨rfl,eq⟩))
    have := h 0 1 (by decide) (.inl ⟨rfl,_,realSite t i 5 hi (by decide),eq.symm ▸ A,B⟩)
    have := h 3 5 (by decide) (.inr (.inl ⟨rfl,A⟩))
    have := h 1 2 (by decide) (.inl ⟨rfl,_,realSite t i 4 hi (by decide),C,D⟩)
    have := h 2 4 (by decide) (.inr (.inl ⟨rfl,edgeRev D⟩))
    rcases cases6 with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have pos (x : Nat) : 0<6*z+ind z x := by omega
  have A := adjacent 0 2 (by decide) (by decide) (by simp [ind,zero,off]) (pos _)
  have B := adjacent 2 4 (by decide) (by decide) (by simp [ind,zero,off]) (pos _)
  have C := adjacent 4 1 (by decide) (by decide) (by simp [ind,zero,off]) (pos _)
  have D := adjacent 1 3 (by decide) (by decide) (by simp [ind,zero,off]) (pos _)
  have E := adjacent 3 5 (by decide) (by decide) (by simp [ind,zero,off]) (pos _)
  have := h 0 2 (by decide) (.inr (.inl ⟨rfl,A⟩))
  have := h 1 2 (by decide) (.inl ⟨rfl,_,realSite t i 4 hi (by decide),edgeRev C,edgeRev B⟩)
  have := h 1 3 (by decide) (.inr (.inl ⟨rfl,D⟩))
  have := h 2 4 (by decide) (.inr (.inl ⟨rfl,B⟩))
  have := h 3 5 (by decide) (.inr (.inl ⟨rfl,E⟩))
  rcases cases6 with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
end Grid.Seams
