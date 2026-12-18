import Faces
import Five
namespace Grid
open V Five
set_option maxHeartbeats 2500000
inductive Zone
| strip (i j : Nat)
| rim
def zone (t : Nat) : Zone → V → Prop
| .strip i j, s k r => k=i ∧ 3*j≤r ∧ r≤3*j+2
| .strip i j, o k r => k=i ∧ 3*j+1≤r ∧ r≤3*j+2
| .strip _ _, e _ _ => False
| .rim, s _ _ => False
| .rim, e i r => i=0 ∨ i=3*t+2 ∨ r=0 ∨ r=6*t
| .rim, o _ r => r=0 ∨ r=6*t
def resident (t : Nat) : Zone → Nat
| .strip i j => t*(j/2)+i/3
| .rim => t*t
theorem zoneFixed (t z : Nat) (ht : 0<t) (hz : z<t*t) (f : Paint) (p : Pattern)
    (b : Zone) (ne : resident t b ≠ z) (v : V) (hv : zone t b v) :
    paint (change t z f p) v = paint f v := by
  have i := Nat.mod_lt z ht
  have _j := Nat.div_lt_of_lt_mul hz
  have key (u r : Nat) (k : resident t (.strip u r) ≠ z) :
      ¬(u/3=z%t ∧ r/2=z/t) := by
    rintro ⟨a,b⟩
    apply k
    simp only [resident,a,b,Nat.div_add_mod]
  cases b with
  | rim =>
    cases v <;> simp only [zone] at hv
    · apply Eout; simp only [target]; omega
    · apply Oout; simp only [target]; omega
  | strip u r =>
    have := key u r ne
    cases v <;> simp only [zone] at hv
    · apply Oout; simp only [target]; omega
    · apply Dout; simp only [target]; omega
structure Layout (t b : Nat) where
  group : Nat → Zone
  endpoint : Nat → Nat → V
  sites : ∀ i, i<b → ∀ j, j<6 → zone t (group i) (endpoint i j)
inductive Pin
| face (q : Ring)
| attach (i : Nat)
variable {t b : Nat} (d : Layout t b)
noncomputable def boss : Pin → Nat
| .face q => owner t q.face
| .attach i => resident t (d.group i)
def number (b : Nat) : Pin → Nat | .face _ => b | .attach i => i
def holds (f u : Paint) : Pin → Prop
| .face q => q.seq.map (paint u) = q.seq.map (paint f)
| .attach i => ∀ v, zone t (d.group i) v → paint u v=paint f v
theorem untouched (ht : t>0) (z : Nat) (hz : z<t*t) (q : Pin)
    (f : Paint) (p : Pattern) (h : boss d q ≠ z) : holds d f (change t z f p) q := by
  cases q with
  | attach i => exact zoneFixed _ _ ht hz _ _ _ h
  | face q =>
    apply transfer f _ [q] _ q (by simp)
    intro a ha
    simp at ha
    subst a
    exact distant _ _ _ _ _ h
theorem stage1 (ht : t>0) (pins : List Pin) (f : Paint) (hf : Proper t f)
    (l : List Nat) (nd : l.Nodup) (choices : Nat → Index)
    (free : ∀ z ∈ l, z<t*t ∧ z ∉ pins.map (boss d)) :
    ∃ u, Proper t u ∧ (∀ q ∈ pins, holds d f u q) ∧
      ∀ z ∈ l, mark (view u (target t z))=(choices z).val := by
  induction l with
  | nil =>
    refine ⟨_,hf,?_,by simp⟩
    intro q _
    cases q <;> simp [holds]
  | cons z l ih =>
    obtain ⟨notin,n⟩ := List.nodup_cons.mp nd
    obtain ⟨u,k,m,r⟩ := ih n (fun i hi => free i (by simp [hi]))
    let p := sample (choices z).val
    refine ⟨change t z u p,patched _ _ _ _ k (by simp [target]),?_,?_⟩
    · intro q hq
      obtain ⟨hz,nh⟩ := free z (by simp)
      have v := untouched d ht z hz q u p (fun e => nh (List.mem_map.mpr ⟨q,hq,e⟩))
      have w := m q hq
      cases q with
      | attach i => exact fun a ha => (v a ha).trans (w a ha)
      | face a => exact Eq.trans v w
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · rw [written]
        exact sample_ok _ (choices _).isLt
      · rw [distant _ _ _ _ _ (by rw [own]; exact fun e => notin (e ▸ h))]
        exact r i h
def exterior (f : Paint) (i : Nat) := (List.range 6).map (fun j => (paint f (d.endpoint i j)).val)
theorem compatible (f : Paint) (i : Nat) :
    ∃ a : Index → Code, (∀ j, Wide.ok (exterior d f i) (a j)=true) ∧
      ∀ j k, signature (a j)=signature (a k) → j=k := by
  apply Five.choices
  · simp [exterior]
  · intro j hj
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    exact Fin.isLt _
end Grid
