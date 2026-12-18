import Results
import Dual
namespace Layout
open Chain Cut Rank Boundary
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
def minority (a b c d e : Nat) :=
  let ds := [(b+3-a)%3,(c+3-b)%3,(d+3-c)%3,(e+3-d)%3,(a+3-e)%3]
  (indexed ds).filterMap fun (v,i) => if ds.count v == 1 then some i else none
theorem uniqueMark : ∀ a b c d e : Fin 3, a.val≠b.val → b.val≠c.val → c.val≠d.val →
    d.val≠e.val → e.val≠a.val → (minority a b c d e).length=1 := by native_decide
def indicator (i a c d e f : Nat) : Walk5 :=
  ⟨(i,a),(i,c),(i,d),(i,e),(i,f),fun _ _ _ _ _ => True⟩
def witness (b i : Nat) :=
  if role b i == 0 then indicator i 13 16 22 17 21 else
  if role b i == 1 then indicator i 0 21 22 27 25 else indicator i 1 2 8 15 11
def observed (s : State) (w : Walk5) :=
  minority (s w.a.1 w.a.2) (s w.b.1 w.b.2) (s w.c.1 w.c.2)
    (s w.d.1 w.d.2) (s w.e.1 w.e.2)
theorem agrees (b i : Nat) (s : State) : observed s (witness b i) = mark (role b i) (s i) := by
  unfold witness mark
  split <;> first | rfl | split <;> rfl
theorem distinct (b i j : Nat) (h : witness b i = witness b j) : i=j := by
  have key (k : Nat) : (witness b k).a.1=k := by
    unfold witness
    split <;> first | rfl | split <;> rfl
  rw [← key i,h,key]
theorem real (b i : Nat) (hi : i<b) : cycle b (witness b i) := by
  have lift (a c d e f : Nat) (h1 : Internal (mid b i) a c) (h2 : Internal (mid b i) c d)
      (h3 : Internal (mid b i) d e) (h4 : Internal (mid b i) e f)
      (h5 : Internal (mid b i) f a) (hn : [a,c,d,e,f].Nodup) :
      cycle b (indicator i a c d e f) :=
    ⟨internalAdj hi h1,internalAdj hi h2,internalAdj hi h3,internalAdj hi h4,
      internalAdj hi h5,by simpa [indicator] using hn⟩
  unfold witness
  rw [← roleMid b i hi] at lift
  have hr := roleBound b i
  have : role b i=0 ∨ role b i=1 ∨ role b i=2 := by omega
  rcases this with hh|hh|hh <;> rw [hh] at lift ⊢ <;> simp <;>
    apply lift <;> decide
theorem genuine (b : Nat) (s : State) (h : Coloring b s) (w : Walk5) (hw : cycle b w) :
    (observed s w).length=1 := by
  obtain ⟨a,c,d,e,f,_⟩ := hw
  exact uniqueMark ⟨_,h.1 _ a.1⟩ ⟨_,h.1 _ c.1⟩ ⟨_,h.1 _ d.1⟩ ⟨_,h.1 _ e.1⟩
    ⟨_,h.1 _ f.1⟩ (h.2 _ _ a) (h.2 _ _ c) (h.2 _ _ d) (h.2 _ _ e) (h.2 _ _ f)
theorem fullVectors (b : Nat) (hb : 2≤b) (ws : List Walk5)
    (cycles : ∀ w ∈ ws, cycle b w) (viable : ∃ s, solution b ws s) :
    ∃ f : Nat → State, (∀ t, t<3^(b-2*ws.length) → solution b ws (f t)) ∧
      ∀ t u, t<3^(b-2*ws.length) → u<3^(b-2*ws.length) →
      (∀ w, cycle b w → observed (f t) w = observed (f u) w) → t=u := by
  obtain ⟨f,hf,hin⟩ := (pinning b hb ws cycles viable).2.2.2.1
  refine ⟨f,hf,?_⟩
  intro t u ht hu he
  apply hin t u ht hu
  apply List.map_congr_left
  intro i hi
  simpa only [agrees] using he _ (real b i (List.mem_range.mp hi))
#print axioms fullVectors
end Layout
