import Slots
namespace Grid
open V Node
set_option maxHeartbeats 5000000
def Btm (t i : Nat) := ri t false (i+1)
def Top (t i : Nat) := ri t true (6*t+4-i+1)
def Left (t r : Nat) := if r=0 then ri t false 0 else ri t true (12*t+6-r)
def Right (t r : Nat) := if r=6*t then ri t true 0 else ri t false (6*t+6+r)
def sideSpec (t r i : Nat) (x : Node) :=
  (r=0 ∧ x=Btm t i) ∨ (r=6*t ∧ x=Top t i) ∨
  (i=0 ∧ x=Left t r) ∨ (i=6*t+4 ∧ x=Right t r)
theorem horizEq {r i y j : Nat} : hor r i=hor y j ↔ i=j ∧ r=y := by
  unfold hor; split <;> split <;> simp <;> omega
theorem sideHooks {t i r : Nat} {x : Node} (hi : i≤6*t+4) (hr : r≤6*t) :
    Hook t (hor r i) x ↔ sideSpec t r i x := by
  constructor
  · intro k
    rcases casesHook k with ⟨u,q,m,_,_,_,eq,_⟩|⟨rev,p,hp,v,rfl⟩
    · unfold hor at eq; split at eq <;> contradiction
    cases rev
    · simp only [point,Bool.false_eq_true,if_false] at v
      split at v
      · obtain ⟨e,h⟩ := horizEq.mp v
        by_cases m : p=0
        · right;right;left; simp [Left,e,h,m]
        · left; exact ⟨h,by unfold Btm; rw [show i+1=p by omega]⟩
      · have z : hor r i=hor (p-(6*t+6)) (6*t+4) := by
          rw [v]; unfold hor; rw [if_pos (by omega),show (6*t+4)/2 = 3*t+2 by omega]
        obtain ⟨u,w⟩ := horizEq.mp z
        right;right;right
        exact ⟨u,by rw [Right,if_neg (by omega),show 6*t+6+r=p by omega]⟩
    · simp only [point,if_true] at v
      split at v
      · obtain ⟨e,h⟩ := horizEq.mp v
        by_cases m : p=0
        · right;right;right; simp [Right,e,h,m]
        · right;left; exact ⟨h,by unfold Top; rw [show 6*t+4-i+1=p by omega]⟩
      · have z : hor r i=hor (6*t-(p-(6*t+6))) 0 := by rw [v]; simp [hor]
        obtain ⟨u,w⟩ := horizEq.mp z
        right;right;left
        exact ⟨u,by rw [Left,if_neg (by omega),show 12*t+6-r=p by omega]⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · have h := decodeRim t false (i+1) (by omega)
      simpa [point,Btm,show i+1<6*t+6 by omega] using h
    · have h := decodeRim t true (6*t+4-i+1) (by omega)
      simpa [point,Top,show 6*t+4-i+1<6*t+6 by omega,show 6*t+4-(6*t+4-i)=i by omega] using h
    · unfold Left; split
      · rename_i e; subst r; simpa [point] using decodeRim t false 0 (by omega)
      · have h := decodeRim t true (12*t+6-r) (by omega)
        rw [point,if_neg (by omega)] at h
        simpa [hor,show 6*t-(12*t+6-r-(6*t+6))=r by omega] using h
    · unfold Right; split
      · rename_i e; subst r
        simpa [point] using decodeRim t true 0 (by omega)
      · have h := decodeRim t false (6*t+6+r) (by omega)
        rw [point,if_neg (by omega)] at h
        simpa [hor,show (6*t+4)%2=0 by omega,show (6*t+4)/2=3*t+2 by omega,
          show 6*t+6+r-(6*t+6)=r by omega] using h
theorem subHooks {t i r : Nat} {x : Node} (hi : i<3*t+2) (hr : r<6*t) :
    Hook t (s i r) x ↔ x=inner t i r 0 ∨ x=inner t i r 1 := by
  constructor
  · intro h
    rcases casesHook h with ⟨u,q,m,_,_,k,eq,rfl⟩|⟨rev,p,_,eq,_⟩
    · cases eq
      rcases show m=0 ∨ m=1 by omega with rfl|rfl <;> simp
    · simp only [point,hor] at eq
      repeat' first | contradiction | split at eq
  · rintro (rfl|rfl) <;> exact innerHook t i r _ hi hr (by decide)
end Grid
