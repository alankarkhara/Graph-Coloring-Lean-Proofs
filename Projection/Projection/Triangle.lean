import RingLower
namespace Ring
open Census Width Minimal Transfer Projection Classical
variable {k : Nat} {C P : Type} {loc : P → Fin 3}
theorem completeEdge (i j : Fin 3) (h : i≠j) : edge i j := by unfold edge;omega
theorem triple {a b c : C} (u : a≠b) (v : a≠c) (t : b≠c)
 (B : Fin 3 → C → Prop) (h : blocked B) (i j m : Fin 3)
 (ij : i≠j) (im : i≠m) (jm : j≠m) (x : B i a) (y : B j b) (z : B m c) : False := by
 let g := fun r => if r=i then a else if r=j then b else c
 have e (r : Fin 3) : r=i ∨ r=j ∨ r=m := by omega
 apply h g
 · intro r s d
   have n : r≠s := fun k => loop (by decide) r (k.symm ▸ d)
   rcases e r with l|l|l <;> rcases e s with p|p|p <;>
     rw [l,p] at n ⊢ <;> simp only [g,if_pos,if_neg,Ne.symm ij,Ne.symm im,Ne.symm jm] <;>
     first | exact False.elim (n rfl) | exact u | exact v | exact t | exact Ne.symm u | exact Ne.symm v | exact Ne.symm t
 intro r;rcases e r with k|k|k
 · rw [k];simpa [g] using x
 · rw [k];simpa [g,Ne.symm ij] using y
 rw [k];simpa [g,Ne.symm im,Ne.symm jm] using z

theorem doubleLower (w : Universe C) (z : Universe P) (q : 3≤w.xs.length)
 (orig : ∀ i,ports z loc i=w.xs.length-1)
 (ex : express (relation edge loc : (P → C) → Prop) (small k)) :
 2*(w.xs.length-1)≤k := by
 obtain ⟨⟨a,_⟩,rich⟩ := palette w q
 obtain ⟨b,ba,_⟩ := rich a a
 obtain ⟨c,ca,cb⟩ := rich a b
 let L := fun i : Fin 3 => if i=2 then pair b c else fun t => t=a
 have size (i) : 1≤card w (L i) ∧ card w (L i)≤2 := by
   dsimp only [L];split
   · rw [two w (Ne.symm cb)];decide
   rw [one];decide
 have bad : blocked L := by
   intro f g l
   have s : f 0=a := by simpa [L] using l 0
   have t : f 1=a := by simpa [L] using l 1
   exact g 0 1 (completeEdge _ _ (by decide)) (s.trans t.symm)
 obtain ⟨B,h,s,S,l,m⟩ := test w z q orig ex L size bad
 have hit (i j : Fin 3) (u : i≠2) (v : j≠2) (d : i≠j) : w.xs.length-1≤load z loc S i := by
   have p : card w (B i)≤card w (fun t => t=a) := by
     apply mono
     intro t ht;apply byContradiction;intro no
     have y := s j a (by simp [L,v])
     by_cases e : t=c
     · exact triple no (by rw [e];exact cb) (Ne.symm ba) B h i j 2 d u v ht y (s 2 b (by simp [L,pair]))
     exact triple no e (Ne.symm ca) B h i j 2 d u v ht y (s 2 c (by simp [L,pair]))
   rw [one] at p;have := m i;omega
 have b := hit 0 1 (by decide) (by decide) (by decide)
 have d := hit 1 0 (by decide) (by decide) (by decide)
 have e : load z loc S 0+load z loc S 1≤card z S := by
   unfold load card;generalize z.xs=xs
   induction xs with
   | nil => exact Nat.le_refl _
   | cons i xs ih =>
     rw [step,step,step];split <;> split <;> split <;> first | omega | simp_all
 omega

theorem triLower (u : Universe (Fin 3)) (len : u.xs.length=3)
 (w : Universe C) (z : Universe P) (q : 3≤w.xs.length)
 (orig : ∀ i,ports z loc i=w.xs.length-1)
 (ex : express (relation edge loc : (P → C) → Prop) (small k)) :
 3*(w.xs.length-2)≤k := by
 obtain ⟨⟨a,_⟩,rich⟩ := palette w q
 obtain ⟨b,ba,_⟩ := rich a a
 have bad : blocked (fun _ : Fin 3 => pair a b) := by
   intro f p l
   have x := p 0 1 (completeEdge _ _ (by decide))
   have y := p 0 2 (completeEdge _ _ (by decide))
   have z := p 1 2 (completeEdge _ _ (by decide))
   rcases l 0 with g|g <;> rcases l 1 with h|h <;> rcases l 2 with k|k <;>
     first | exact x (g.trans h.symm) | exact y (g.trans k.symm) | exact z (h.trans k.symm)
 obtain ⟨B,h,s,S,l,m⟩ := test w z q orig ex _ (fun _ => by rw [two w (Ne.symm ba)];decide) bad
 have g (i) : w.xs.length-2≤load z loc S i := by
   have t : card w (B i)≤card w (pair a b) := by
     apply mono;intro c hc;apply byContradiction;intro no
     have r : ∃ j k : Fin 3,i≠j ∧ i≠k ∧ j≠k := by
       by_cases g : i=0
       · exact ⟨1,2,by omega,by omega,by decide⟩
       by_cases t : i=1
       · exact ⟨0,2,g,by omega,by decide⟩
       exact ⟨0,1,g,t,by decide⟩
     obtain ⟨j,k,u,v,d⟩ := r
     exact triple (fun e => no (.inl e)) (fun e => no (.inr e)) (Ne.symm ba) B h i j k u v d hc
       (s j a (.inl rfl)) (s k b (.inr rfl))
   rw [two w (Ne.symm ba)] at t;have := m i;omega
 have t := massFloor _ _ g u.xs
 rw [len,←tally] at t;omega
end Ring
theorem Ring.exactCycle {n k : Nat} {C P : Type} {loc : P → Fin n}
 (u : Census.Universe (Fin n)) (len : u.xs.length=n) (hn : 3≤n)
 (w : Census.Universe C) (z : Census.Universe P) (q : 3≤w.xs.length)
 (orig : ∀ i,Census.ports z loc i=w.xs.length-1) :
 Projection.express (Width.relation Ring.edge loc : (P → C) → Prop) (Width.small k) ↔
 Ring.target n w.xs.length≤k := by
 constructor
 · intro h;unfold Ring.target;split
   · rename_i e;subst n
     have := Ring.doubleLower w z q orig h;have := Ring.triLower u len w z q orig h;omega
   exact Ring.longLower u len (by omega) w z q orig h
 intro h
 apply (Projection.witness _ _).mpr
 intro x b
 obtain ⟨S,s,r⟩ := (Projection.witness _ _).mp (Ring.upper u len hn w z q orig) x b
 exact ⟨S,(Census.bound z _ _).mpr (Nat.le_trans ((Census.bound z _ _).mp s) h),r⟩
