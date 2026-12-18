import Integrate7
namespace Matrix7
open Grid Grid.Seams
abbrev Form := Weight
abbrev Row := Form → Int
def anti (w : Form) := ∀ x y, w y x = -w x y
def plus (u v : Form) : Form := fun x y => u x y + v x y
def minus (u v : Form) : Form := fun x y => u x y - v x y
def linear (f : Row) := ∀ u v, f (plus u v) = f u + f v ∧ f (minus u v) = f u - f v
def zero (xs : List Row) (w : Form) := ∀ f ∈ xs, f w % 3 = 0
def independent : List Row → Prop
  | [] => True
  | f::fs => (∃ w, anti w ∧ f w % 3 ≠ 0 ∧ zero fs w) ∧ independent fs
-- Three coefficients are represented by 0, 1 and -1.
inductive span : List Row → Row → Prop
  | nil {f} : (∀ w, anti w → f w % 3 = 0) → span [] f
  | skip {f g fs} : span fs f → span (g::fs) f
  | pos {f g fs} : span fs (fun w => f w - g w) → span (g::fs) f
  | neg {f g fs} : span fs (fun w => f w + g w) → span (g::fs) f
theorem addAnti {u v} (hu : anti u) (hv : anti v) : anti (plus u v) := by
  intro x y
  simp only [plus,hu x y,hv x y]; omega
theorem subAnti {u v} (hu : anti u) (hv : anti v) : anti (minus u v) := by
  intro x y
  simp only [minus,hu x y,hv x y]; omega
theorem separate {fs : List Row} (hl : ∀ g ∈ fs, linear g) (hi : independent fs)
    (f : Row) (hf : linear f) (hk : ∀ w, anti w → zero fs w → f w%3=0) : span fs f := by
  induction fs generalizing f with
  | nil => exact .nil fun w h => hk w h (by simp [zero])
  | cons g gs ih =>
    obtain ⟨⟨v,hv,hn,hz⟩,hs⟩ := hi
    have lg := hl g (by simp)
    have ls (t) (ht : t ∈ gs) := hl t (by simp [ht])
    have lemma1 (r : Row) (hr : linear r) (h0 : r v%3=0)
        (ker : ∀ w, anti w → zero (g::gs) w → r w%3=0) : span gs r := by
      apply ih ls hs r hr
      intro w hw he
      have aux (u : Form) (hu : anti u) (hz' : zero gs u) (hg : g u%3=0) : r u%3=0 := by
        apply ker u hu
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact hg
        · exact hz' t ht
      have a := aux w hw he
      have b := aux (plus w v) (addAnti hw hv) (by
        intro t ht; rw [(ls t ht w v).1]; have := he t ht; have := hz t ht; omega)
      have c := aux (minus w v) (subAnti hw hv) (by
        intro t ht; rw [(ls t ht w v).2]; have := he t ht; have := hz t ht; omega)
      rw [(lg w v).1,(hr w v).1] at b
      rw [(lg w v).2,(hr w v).2] at c
      have hu : g w%3=0 ∨ g w%3=1 ∨ g w%3=2 := by omega
      have ht : g v%3=1 ∨ g v%3=2 := by omega
      rcases hu with hu|hu|hu <;> rcases ht with ht|ht <;> omega
    by_cases h : f v%3=0
    · exact .skip (lemma1 f hf h hk)
    by_cases he : (f v - g v)%3=0
    · apply span.pos
      apply lemma1 _ _ he
      · intro w hw hw'; have := hk w hw hw'; have := hw' g (by simp); try dsimp
        all_goals omega
      · intro u w; dsimp; obtain ⟨a,b⟩ := hf u w; obtain ⟨c,d⟩ := lg u w; constructor <;> omega
    · apply span.neg
      apply lemma1
      · intro u w; dsimp; obtain ⟨a,b⟩ := hf u w; obtain ⟨c,d⟩ := lg u w; constructor <;> omega
      · have hu : f v%3=1 ∨ f v%3=2 := by omega
        have ht : g v%3=1 ∨ g v%3=2 := by omega
        rcases hu with hu|hu <;> rcases ht with ht|ht <;> omega
      · intro w hw hw'; have := hk w hw hw'; have := hw' g (by simp); try dsimp
        all_goals omega
end Matrix7
