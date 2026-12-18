import Belts
namespace Grid
open Five
set_option maxHeartbeats 2000000
structure State where
  core : Paint
  blocks : Nat → Code
variable {t b : Nat} (d : Layout t b)
def good (s : State) := Proper t s.core ∧ ∀ i, i<b → Wide.ok (exterior d s.core i) (s.blocks i)=true
def agrees (pins : List Pin) (s u : State) :=
  (∀ q ∈ pins, holds d s.core u.core q) ∧
  ∀ i, i ∈ pins.map (number b) → u.blocks i=s.blocks i
def code (t : Nat) (u : State) := fun z => mark (view u.core (target t z))
noncomputable def pick (f : Paint) (i : Nat) := Classical.choose (compatible d f i)
def pickSpec (f : Paint) (i : Nat) := Classical.choose_spec (compatible d f i)
theorem stage2 (s : State) (hs : good d s) (pins : List Pin) (f : Paint)
    (hf : Proper t f) (k : ∀ q ∈ pins, holds d s.core f q) (a : Nat → Index) :
    ∃ u, good d u ∧ agrees d pins s u ∧ u.core=f ∧
       ∀ i, i ∉ pins.map (number b) → u.blocks i = pick d f i (a i) := by
  let c := fun i => if i ∈ pins.map (number b) then s.blocks i else pick d f i (a i)
  refine ⟨⟨f,c⟩,⟨hf,?_⟩,⟨k,fun i h => if_pos h⟩,rfl,fun i h => if_neg h⟩
  intro i hi
  change Wide.ok (exterior d f i) (c i)=true
  dsimp only [c]
  split
  · rename_i h
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
    have m := k q hq
    cases q with
    | face z => simp [number] at eq; omega
    | attach z =>
      simp [number] at eq
      subst z
      have hw : exterior d f i = exterior d s.core i := by
        apply List.map_congr_left
        intro j hj
        exact congrArg Fin.val (m _ (d.sites i hi j (List.mem_range.mp hj)))
      rw [hw]
      exact hs.2 i hi
  · exact (pickSpec d f i).1 _
theorem independent (ht : t>0) (pins : List Pin) (s : State) (hs : good d s) :
    ∃ (l r : List Nat) (F : (Nat → Index) → (Nat → Index) → State),
    l.Nodup ∧ r.Nodup ∧ t*t ≤ l.length+pins.length ∧ b ≤ r.length+pins.length ∧
    (∀ z ∈ l, z<t*t) ∧ (∀ i ∈ r, i<b) ∧
    (∀ a c, good d (F a c) ∧ agrees d pins s (F a c) ∧
      ∀ z ∈ l, code t (F a c) z=(a z).val) ∧
    (∀ a c e, ∀ i ∈ r, signature ((F a c).blocks i)=signature ((F a e).blocks i) → c i=e i) := by
  obtain ⟨nl,bl,hl⟩ := avail (t*t) (pins.map (boss d))
  obtain ⟨nr,br,hr⟩ := avail b (pins.map (number b))
  rw [List.length_map] at bl br
  have h (a) := stage1 d ht pins s.core hs.1 _ nl a hl
  let f := fun a => Classical.choose (h a)
  have v (a c) := stage2 d s hs pins (f a) (Classical.choose_spec (h a)).1
    (Classical.choose_spec (h a)).2.1 c
  let F := fun a c => Classical.choose (v a c)
  refine ⟨_,_,F,nl,nr,bl,br,fun z hz => (hl z hz).1,fun i hi => (hr i hi).1,?_,?_⟩
  · intro a c
    obtain ⟨k,m,u,_⟩ := Classical.choose_spec (v a c)
    refine ⟨k,m,?_⟩
    intro z hz
    dsimp only [code,F]
    rw [u]
    exact (Classical.choose_spec (h a)).2.2 z hz
  · intro a c e i hi eq
    dsimp only [F] at eq
    rw [(Classical.choose_spec (v a c)).2.2.2 i (hr i hi).2,
        (Classical.choose_spec (v a e)).2.2.2 i (hr i hi).2] at eq
    exact (pickSpec d (f a) i).2 _ _ eq
#print axioms independent
end Grid
