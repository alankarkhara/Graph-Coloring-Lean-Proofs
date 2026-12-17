import Extremum
namespace Census
open Width Transfer Projection
variable {C V P : Type} {E : V → V → Prop}
theorem palette (w : Universe C) (q : 3≤w.xs.length) : (∃ _a : C, True) ∧ Rich C := by
 have z : card w (fun _ => True)=w.xs.length := by simp [card,number]
 refine ⟨(pos w (fun _ => True)).mp (by omega),?_⟩
 intro a b
 apply (pos w (fun c => c≠a ∧ c≠b)).mp
 have t : card w (fun c => ¬(c≠a ∧ c≠b)) ≤ card w (fun c => c=a)+1 := by
   apply single w.nd b
   intro c h;by_cases m : c=a
   · exact .inl m
   exact .inr (Classical.byContradiction fun n => h ⟨m,n⟩)
 have g : card w (fun c => c=a)=1 := unique w a rfl (fun _ h => h)
 have := compl w (fun c => c≠a ∧ c≠b)
 omega
theorem exactTree (u : Universe V) (w : Universe C) (z : Universe P) (T : Tree E)
 (v : V) (q : 3≤w.xs.length) (loc : P → V)
 (orig : Original u E w.xs.length (ports z loc)) :
 ∃ h, Maximum u E w.xs.length h ∧
 (∀ r, express (relation E loc : (P → C) → Prop) (small r) ↔
    (w.xs.length-2)*h+2≤r) ∧
 (w.xs.length=3 → ∃ d, Diameter E d ∧ h=d+1 ∧ (w.xs.length-2)*h+2=d+3) ∧
 (4≤w.xs.length → (∀ x,deg u.xs E (fun _ => True) x≤3) → h=u.xs.length) := by
 obtain ⟨⟨a,_⟩,r⟩ := palette w q
 exact originalFormula u w z T v a r q loc orig
def Sharp (w : Universe C) (W m : Nat) :=
 (∀ (V P : Type) (u : Universe V) (z : Universe P) (E : V → V → Prop) (loc : P → V)
    (x : P → C) (S : P → Prop), Tree E →
    (∀ v,deg u.xs E (fun _ => True) v≤w.xs.length) →
    express (relation E loc : (P → C) → Prop) (small W) → Prime E loc x S → card z S≤m) ∧
 (∃ (V P : Type) (u : Universe V) (z : Universe P) (E : V → V → Prop) (loc : P → V)
    (x : P → C) (S : P → Prop), Tree E ∧ Original u E w.xs.length (ports z loc) ∧
    express (relation E loc : (P → C) → Prop) (small W) ∧ Prime E loc x S ∧ card z S=m)
theorem extremalTransfer (w : Universe C) (q : 3≤w.xs.length) (K : Nat) (k : 1≤K) :
 ∃ N, Largest w.xs.length K N ∧ Sharp w ((w.xs.length-2)*K+2) ((w.xs.length-2)*N+2) := by
 obtain ⟨⟨a,_⟩,r⟩ := palette w q
 obtain ⟨N,g⟩ := existsLargest q k
 exact ⟨N,g,fun _ _ u z _ _ _ _ t _ d h => upperWord u w z t a r q g d h,
    attainWord w a r q g⟩
theorem budgetEq (u : Universe V) (w : Universe C) (z : Universe P) (T : Tree E)
 (q : 3≤w.xs.length) (loc : P → V) (W : Nat) (l : w.xs.length≤W) :
 express (relation E loc : (P → C) → Prop) (small W) ↔
 Budget w ((W-2)/(w.xs.length-2)) E loc := by
 obtain ⟨⟨a,_⟩,r⟩ := palette w q
 unfold Budget
 rw [generalWidth u w z T a r (by omega),generalWidth u w z T a r (by omega)]
 have g : 0<w.xs.length-2 := by omega
 constructor
 · intro h F f
   have e := h F f
   have d : card u F≤(W-2)/(w.xs.length-2) := by
     apply (Nat.le_div_iff_mul_le g).mpr;rw [Nat.mul_comm];omega
   exact Nat.add_le_add_right (Nat.mul_le_mul_left _ d) _
 intro h F f
 have := h F f
 have := Nat.mul_div_le (W-2) (w.xs.length-2)
 omega
theorem arbitraryBudget (w : Universe C) (q : 3≤w.xs.length) (W : Nat) (l : w.xs.length≤W) :
 ∃ N, Largest w.xs.length ((W-2)/(w.xs.length-2)) N ∧ Sharp w W ((w.xs.length-2)*N+2) := by
 have k : 1≤(W-2)/(w.xs.length-2) := by
   apply (Nat.le_div_iff_mul_le (by omega)).mpr;rw [Nat.one_mul];omega
 obtain ⟨N,g,up,⟨V,P,u,z,E,loc,x,S,t,o,b,h,e⟩⟩ := extremalTransfer w q _ k
 refine ⟨N,g,?_,V,P,u,z,E,loc,x,S,t,o,(budgetEq u w z t q loc W l).mpr b,h,e⟩
 intro A B i j G f y R s d m p
 exact up A B i j G f y R s d ((budgetEq i w j s q f W l).mp m) p
end Census
