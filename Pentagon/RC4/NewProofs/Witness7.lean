import Placement
namespace Grid
open V Node Five
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
def labelsOK (w ids : List Nat) :=
  let cs := ids.map Wide.pool
  let supp := fun q => (List.range 5).filter fun k => cs.any (fun c => Wide.mark c q == [k])
  cs.all (Wide.ok w) && Wide.qs.all (fun q => decide (3 ≤ (supp q).length)) &&
    decide (38 ≤ Wide.qs.foldr (fun q n => (supp q).length+n) 0)
theorem tests : ((Wide.words 6).zip Wide.picks).all (fun a => labelsOK a.1 a.2) = true := by
  native_decide
theorem localWide {w : List Nat} (s : w.length=6) (m : ∀ i ∈ w, i<3) :
    ∃ P : List Nat → List Nat, (∀ q ∈ Wide.qs, (P q).Nodup ∧ 3≤(P q).length ∧
      ∀ k ∈ P q, k<5 ∧ ∃ c, Wide.ok w c=true ∧ Wide.mark c q=[k]) ∧
      38 ≤ Wide.qs.foldr (fun q n => (P q).length+n) 0 := by
  have h := Wide.covers w m
  rw [s] at h
  obtain ⟨l,hl⟩ := Wide.paired _ _ (Wide.cases729.1.trans Wide.cases729.2.1.symm) _ h
  have z := List.all_eq_true.mp tests _ hl
  simp only [labelsOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at z
  refine ⟨fun q => (List.range 5).filter fun k => (l.map Wide.pool).any (fun c => Wide.mark c q == [k]),?_,z.2⟩
  intro q hq
  refine ⟨List.Nodup.sublist (List.filter_sublist _) (List.nodup_range 5),z.1.2 _ hq,?_⟩
  intro k hk
  obtain ⟨r,p⟩ := List.mem_filter.mp hk
  obtain ⟨c,hc,eq⟩ := List.any_eq_true.mp p
  exact ⟨List.mem_range.mp r,_,z.1.1 _ hc,eq_of_beq eq⟩
variable {t b : Nat} {d : Layout t b}
noncomputable def tags (h : Short d) (pins : List (Pentagon d)) :=
  pins.map (fun q => Classical.choose (guard d h q))
def keepsPins (pins : List (Pentagon d)) (s u : State) :=
  ∀ q ∈ pins, (trace d q).map (color u)=(trace d q).map (color s)
theorem transferPins {pins : List (Pentagon d)} {s u : State} (h : Short d)
    (k : agrees d (tags h pins) s u) : keepsPins pins s u := by
  intro q hq
  have z : Classical.choose (guard d h q) ∈ tags h pins := List.mem_map.mpr ⟨q,hq,rfl⟩
  exact Classical.choose_spec (guard d h q) s u (k.1 _ z)
    (fun i e => k.2 i (List.mem_map.mpr ⟨_,z,e.symm⟩))
def wideAt (d : Layout t b) (pins : List (Pentagon d)) (s : State) (i : Nat) :=
  ∃ P : List Nat → List Nat, (∀ q ∈ Wide.qs, (P q).Nodup ∧ 3≤(P q).length ∧
    ∀ k ∈ P q, k<5 ∧ ∃ u, good d u ∧ keepsPins pins s u ∧ Wide.mark (u.blocks i) q=[k]) ∧
    38 ≤ Wide.qs.foldr (fun q n => (P q).length+n) 0
theorem wideFree (h : Short d) (pins : List (Pentagon d)) (s : State) (hs : good d s) (i : Nat)
    (_hi : i<b) (free : i ∉ (tags h pins).map (number b)) : wideAt d pins s i := by
  have l : (exterior d s.core i).length=6 := by simp [exterior]
  obtain ⟨P,r,n⟩ := localWide l (by
    intro j hj
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    exact Fin.isLt _)
  refine ⟨P,?_,n⟩
  intro q hq
  obtain ⟨nd,len,p⟩ := r q hq
  refine ⟨nd,len,?_⟩
  intro k hk
  obtain ⟨m,c,hc,mark⟩ := p _ hk
  let u : State := ⟨s.core,fun j => if j=i then c else s.blocks j⟩
  refine ⟨m,u,⟨hs.1,?_⟩,transferPins h ⟨?_,?_⟩,by simpa [u] using mark⟩
  · intro j hj
    by_cases e : j=i
    · simpa [u,e] using hc
    · simpa [u,e] using hs.2 j hj
  · intro pin _
    cases pin <;> simp [holds,u]
  · intro j hj
    exact if_neg (fun e : j=i => free (e ▸ hj))
theorem manyBlocks (t : Nat) (pins : List (Pentagon (layout t))) (s : State) (hs : good (layout t) s) :
    ∃ r : List Nat, r.Nodup ∧ bc t ≤ r.length+pins.length ∧
    ∀ i ∈ r, i<bc t ∧ wideAt (layout t) pins s i := by
  have h := short (layout t) (fun i _ => placed t i)
  obtain ⟨n,k,p⟩ := avail (bc t) ((tags h pins).map (number (bc t)))
  simp only [tags,List.length_map] at k
  exact ⟨_,n,k,fun i hi => ⟨(p i hi).1,wideFree h pins s hs i (p i hi).1 (p i hi).2⟩⟩
theorem lower (t : Nat) (pins : List (Pentagon (layout t))) (s : State) (hs : good (layout t) s)
    (narrow : ∀ i, i<bc t → ¬wideAt (layout t) pins s i) :
    bc t ≤ pins.length ∧ count t < 33*pins.length := by
  obtain ⟨l,_,k,p⟩ := manyBlocks t pins s hs
  have := (arithmetic t).2.2.1
  cases l with
  | nil => simp at k; omega
  | cons i l =>
    obtain ⟨a,b⟩ := p i (by simp)
    exact False.elim (narrow i a b)
#print axioms lower
end Grid
