import Pairing
import Family7
import CountWords
namespace Grid
theorem arcsOf (t : Nat) (g : Geometry t) (l : List Node) (nd : l.Nodup)
    (liveAll : ∀ v ∈ l, liveN t v) :
    ∃ a : List (Node × Node), a.Nodup ∧ a.length=4*l.length ∧
    ∀ x y, (x,y) ∈ a ↔ x ∈ l ∧ nbr t x y := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons v l ih =>
    obtain ⟨nv,nl⟩ := List.nodup_cons.mp nd
    obtain ⟨b,d,k,m⟩ := ih nl (fun x h => liveAll x (by simp [h]))
    obtain ⟨c,e,r,p⟩ := g.regular v (liveAll v (by simp))
    refine ⟨c.map (Prod.mk v) ++ b,?_,?_,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨ndImage _ _ e (by intro x _ y _ h; exact congrArg Prod.snd h),d,?_⟩
      intro x hx y hy q
      obtain ⟨w,_,f⟩ := List.mem_map.mp hx
      rw [← q,← f] at hy
      exact nv ((m v w).mp hy).1
    · simp [r,k,Nat.mul_succ,Nat.add_comm]
    · intro x y
      simp only [List.mem_append,List.mem_map,Prod.mk.injEq,m,List.mem_cons]
      by_cases h : x=v
      · subst x; simp [p,nv]
      simp [h,Ne.symm h]
def reverseArc (x : Node × Node) := (x.2,x.1)
theorem edgeCount (t : Nat) (ht : 0<t) :
    ∃ s : List (Node × Node), s.Nodup ∧ s.length=2*(198*(t*t)+240*t+53) ∧
      (∀ x ∈ s, (x.2,x.1) ∉ s) ∧ ∀ x y,
        (liveN t x ∧ liveN t y ∧ WN t x y) ↔ (x,y) ∈ s ∨ (y,x) ∈ s := by
  letI : DecidableEq (Node × Node) := Classical.typeDecidableEq _
  have g := geometry t ht
  obtain ⟨a,d,k,m⟩ := arcsOf t g (vertices t) g.nodup (fun x => (g.complete x).mp)
  simp only [g.complete,nbr] at m
  have cl : ∀ x ∈ a, reverseArc x ∈ a ∧ reverseArc x ≠ x := by
    rintro ⟨x,y⟩ h
    obtain ⟨u,v,w⟩ := (m x y).mp h
    refine ⟨(m y x).mpr ⟨v,u,g.symmetric x y w⟩,?_⟩
    intro eq
    have e : y=x := congrArg Prod.fst eq
    subst y
    exact g.simple x u w
  obtain ⟨s,n,r,p,q⟩ := EdgeAudit.pairs reverseArc (fun _ => rfl) a d cl
  rw [g.order] at k
  exact ⟨s,n,by omega,p,fun x y => (m x y).symm.trans (q (x,y))⟩
#print axioms edgeCount
end Grid

namespace Grid
theorem crossingInventory (t : Nat) (ht : 0<t) (side : Node → Bool) :
    ∃ c : List (Node × Node), c.Nodup ∧ (∀ x ∈ c, reverseArc x ∉ c) ∧
    ∀ x y, ((liveN t x ∧ liveN t y ∧ WN t x y) ∧ side x ≠ side y) ↔
      (x,y) ∈ c ∨ (y,x) ∈ c := by
  obtain ⟨s,d,_,u,m⟩ := edgeCount t ht
  refine ⟨s.filter (fun z => side z.1 != side z.2),d.sublist (List.filter_sublist s),?_,?_⟩
  · intro x hx h
    exact u x (List.mem_filter.mp hx).1 (List.mem_filter.mp h).1
  intro x y
  rw [m]
  simp only [List.mem_filter,bne_iff_ne]
  rw [or_and_right,show (side y ≠ side x) ↔ (side x ≠ side y) from ⟨Ne.symm,Ne.symm⟩]
end Grid
