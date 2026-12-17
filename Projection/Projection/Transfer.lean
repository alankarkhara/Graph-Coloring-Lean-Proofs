import Width
import Extremal
namespace Transfer
open Width Classical
variable {V : Type} {E : V → V → Prop} {vs : List V}
noncomputable def number (vs : List V) (P : V → Prop) := (vs.filter (fun v => decide (P v))).length
theorem step (x : V) (P : V → Prop) :
 number (x::vs) P = number vs P + if P x then 1 else 0 := by
 by_cases h : P x <;> simp [number,h]
theorem mono {P Q : V → Prop} (l : ∀ v,P v → Q v) : number vs P ≤ number vs Q := by
 induction vs with
 | nil => exact Nat.le_refl _
 | cons x xs ih =>
   rw [step,step];have := l x;split <;> split <;> first | omega | (rename_i hp hn; exact False.elim (hn (by first | exact g hp | exact this hp)))
theorem strict {P Q : V → Prop} {x : V} (m : x ∈ vs) (l : ∀ v,P v → Q v)
 (p : ¬P x) (q : Q x) : number vs P < number vs Q := by
 induction vs with
 | nil => simp at m
 | cons y ys ih =>
   rw [step,step]
   rcases List.mem_cons.mp m with rfl|h
   · rw [if_neg p,if_pos q]; have := mono (vs:=ys) l;omega
   have := ih h; have := l y
   split <;> split <;> first | omega | (rename_i hp hn; exact False.elim (hn (by first | exact g hp | exact this hp)))
theorem single {P Q : V → Prop} (nd : vs.Nodup) (x : V)
 (l : ∀ v,P v → Q v ∨ v=x) : number vs P ≤ number vs Q + 1 := by
 induction vs with
 | nil => simp [number]
 | cons y ys ih =>
   obtain ⟨a,b⟩ := List.nodup_cons.mp nd
   rw [step,step]
   by_cases e : y=x
   · subst y
     have u : number ys P ≤ number ys Q := by
       have aux (s : List V) (f : x ∉ s) : number s P ≤ number s Q := by
         induction s with
         | nil => exact Nat.le_refl _
         | cons z zs k =>
           simp at f
           have := k f.2
           have g : P z → Q z := fun t => (l z t).resolve_right (Ne.symm f.1)
           rw [step,step];split <;> split <;> first | omega | (rename_i hp hn; exact False.elim (hn (by first | exact g hp | exact this hp)))
       exact aux ys a
     split <;> split <;> omega
   have g : P y → Q y := fun t => (l y t).resolve_right e
   have := ih b
   split <;> split <;> first | omega | (rename_i hp hn; exact False.elim (hn (by first | exact g hp | exact this hp)))
noncomputable def deg (vs : List V) (E : V → V → Prop) (F : V → Prop) (u : V) :=
 number vs (fun v => E u v ∧ F v)
def limit (q p : Nat) := if p=0 then q else q-1
structure Frame (vs : List V) (E : V → V → Prop) (F B : V → Prop)
 (q : Nat) (p : V → Nat) (A : V → Prop) : Prop where
 conn : Conn E A
 start : ∀ v,B v → A v
 sub : ∀ v,A v → F v
 cap : ∀ v,A v → deg vs E A v ≤ limit q (p v)
variable {F B A : V → Prop} {q : Nat} {p : V → Nat}
theorem add (T : Tree E) (nd : vs.Nodup) (hq : 2≤q) (a : Frame vs E F B q p A)
 {x y} (nx : ¬A x) (fx : F x) (ay : A y) (e : E x y)
 (room : deg vs E A y < limit q (p y)) :
 Frame vs E F B q p (fun v => A v ∨ v=x) := by
 refine ⟨growConn T a.conn x y ay e,fun v h => .inl (a.start v h),?_,?_⟩
 · rintro v (h|rfl)
   · exact a.sub _ h
   exact fx
 rintro v (h|rfl)
 · by_cases b : v=y
   · subst v
     have g : deg vs E (fun u => A u ∨ u=x) y ≤ deg vs E A y + 1 :=
       single nd x (fun u t => t.2.imp_left (fun w => ⟨t.1,w⟩))
     omega
   apply Nat.le_trans _ (a.cap v h)
   apply mono
   rintro u ⟨k,w|rfl⟩
   · exact ⟨k,w⟩
   exact False.elim (b (edgeOnly T a.conn u v y nx h ay (T.sym _ _ k) e))
 have g : deg vs E (fun u => A u ∨ u=v) v ≤ number vs (fun _ => False)+1 := by
   apply single nd y
   rintro u ⟨k,w|rfl⟩
   · exact .inr (edgeOnly T a.conn v u y nx w ay k e)
   exact False.elim (T.loop u k)
 have z : number vs (fun _ => False)=0 := by simp [number]
 unfold limit;split <;> omega
theorem enlarge (T : Tree E) (nd : vs.Nodup) (fin : ∀ x,x∈vs) (hq : 2≤q)
 (co : Conn E B) (sub : ∀ v,B v → F v)
 (small : ∀ v,B v → deg vs E B v ≤ q-1)
 (ports : ∀ v,F v → q ≤ deg vs E F v + p v) :
 ∃ A, Frame vs E F B q p A ∧ number vs B ≤ number vs A ∧
     ∀ v,A v → q ≤ deg vs E A v + p v := by
 let P := fun n => ∃ A, Frame vs E F B q p A ∧ number vs A=n
 have first : Frame vs E F B q p B := by
   refine ⟨co,fun _ h => h,sub,?_⟩
   intro v h; have := small v h;unfold limit;split <;> omega
 have bound (G : V → Prop) : number vs G ≤ vs.length := List.length_filter_le _ _
 obtain ⟨n,⟨U,a,rfl⟩,top⟩ := Extremal.boundedMax P vs.length ⟨_,bound B,B,first,rfl⟩
 refine ⟨U,a,mono a.start,?_⟩
 intro y ay
 have f := a.sub y ay
 have k := ports _ f
 by_cases l : ∀ x,E y x → F x → U x
 · have c : deg vs E F y ≤ deg vs E U y := mono (fun x h => ⟨h.1,l x h.1 h.2⟩)
   omega
 have ex : ∃ x,E y x ∧ F x ∧ ¬U x := by
   apply byContradiction; intro no
   exact l (fun x e z => by apply byContradiction; intro w; exact no ⟨x,e,z,w⟩)
 obtain ⟨x,e,fx,nx⟩ := ex
 have sat : limit q (p y) ≤ deg vs E U y := by
   apply Nat.le_of_not_lt;intro room
   have z := add T nd hq a nx fx ay (T.sym _ _ e) room
   have t := top _ (bound (fun v => U v ∨ v=x)) ⟨_,z,rfl⟩
   exact Nat.not_lt_of_le t (strict (fin x) (fun _ h => .inl h) nx (.inr rfl))
 unfold limit at sat;split at sat <;> omega
-- Every bounded connected part of F inherits the order bound on admissible cores.
theorem transferCap (T : Tree E) (nd : vs.Nodup) (fin : ∀ x,x∈vs) (hq : 2≤q)
 (ports : ∀ v,F v → q ≤ deg vs E F v + p v) (K : Nat)
 (bound : ∀ A, Conn E A → (∃ v,A v) →
   (∀ v, A v → deg vs E A v ≤ limit q (p v)) →
   (∀ v, A v → q ≤ deg vs E A v + p v) → number vs A ≤ K)
 (co : Conn E B) (nonempty : ∃ v,B v) (sub : ∀ v,B v → F v)
 (small : ∀ v,B v → deg vs E B v ≤ q-1) : number vs B ≤ K := by
 obtain ⟨A,a,e,h⟩ := enlarge T nd fin hq co sub small ports
 obtain ⟨v,u⟩ := nonempty
 exact Nat.le_trans e (bound A a.conn ⟨v,a.start v u⟩ a.cap h)
end Transfer
