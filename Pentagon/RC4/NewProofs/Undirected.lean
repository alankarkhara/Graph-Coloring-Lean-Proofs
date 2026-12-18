import Replay9
namespace Grid
variable {t : Nat}
def adjPair (x y a b : Node) := (x=a ∧ y=b) ∨ (x=b ∧ y=a)
def usesEdge (p : LiveRing t) (x y : Node) :=
  let q := p.val
  adjPair x y q.a q.c ∨ adjPair x y q.c q.e ∨ adjPair x y q.e q.f ∨
    adjPair x y q.f q.z ∨ adjPair x y q.z q.a
def SameEdges (p q : LiveRing t) := ∀ x y, usesEdge p x y ↔ usesEdge q x y
def turn (p : LiveRing t) : LiveRing t :=
  ⟨⟨p.val.c,p.val.e,p.val.f,p.val.z,p.val.a,p.val.valid.rot,by
    intro i j m; apply p.val.ids; simpa [or_comm,or_left_comm,or_assoc] using m⟩,by
    intro x m; apply p.property; simpa [trace,or_comm,or_left_comm,or_assoc] using m⟩
def back (g : Geometry t) (p : LiveRing t) : LiveRing t :=
  ⟨⟨p.val.z,p.val.f,p.val.e,p.val.c,p.val.a,by
    obtain ⟨a,b,c,d,z,n⟩ := p.val.valid
    exact ⟨g.symmetric _ _ d,g.symmetric _ _ c,g.symmetric _ _ b,g.symmetric _ _ a,g.symmetric _ _ z,
      by simpa [ne_comm,and_comm,and_left_comm,and_assoc] using n⟩,by
    intro i j m; apply p.val.ids; simpa [or_comm,or_left_comm,or_assoc] using m⟩,by
    intro x m; apply p.property; simpa [trace,or_comm,or_left_comm,or_assoc] using m⟩
theorem turned (p : LiveRing t) : SameRing p (turn p) := .basic true _ _ rfl
theorem backed (g : Geometry t) (p : LiveRing t) : SameRing p (back g p) := .basic false _ _ rfl
theorem edgeSame {p q : LiveRing t} (h : SameRing p q) : SameEdges p q := by
  intro x y
  induction h with
  | refl => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | basic k p q e =>
    obtain ⟨⟨a,b,c,d,z,_,_⟩,_⟩ := p
    obtain ⟨⟨f,j,l,m,n,_,_⟩,_⟩ := q
    cases k <;> simp [step5,nodes,trace,rot5,rev5] at e <;>
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e <;>
      simp [usesEdge,adjPair,or_comm,or_left_comm,or_assoc]
theorem options (p : LiveRing t) (y : Node) (h : usesEdge p p.val.a y) :
    y=p.val.c ∨ y=p.val.z := by
  have k := p.val.valid.2.2.2.2.2
  simp at k
  simp [usesEdge,adjPair,k.1.1,k.1.2.1,k.1.2.2.1,k.1.2.2.2] at h
  exact h
theorem follow (p q : LiveRing t) (h : SameEdges p q)
    (a : p.val.a=q.val.a) (b : p.val.c=q.val.c) : p.val.e=q.val.e := by
  have f : usesEdge p p.val.c p.val.e := .inr (.inl (.inl ⟨rfl,rfl⟩))
  have w := (edgeSame (turned q) _ _).mp ((h _ _).mp f)
  rw [b] at w
  rcases options (turn q) p.val.e w with u|u
  · exact u
  change p.val.e=q.val.a at u
  have n := p.val.valid.2.2.2.2.2
  simp at n
  exact False.elim (n.1.2.1 (a.trans u.symm))
theorem aligned (p q : LiveRing t) (h : SameEdges p q)
    (a : p.val.a=q.val.a) (b : p.val.c=q.val.c) : p=q := by
  have tr (u v : LiveRing t) (k : SameEdges u v) : SameEdges (turn u) (turn v) :=
    fun x y => (edgeSame (turned u) x y).symm.trans ((k x y).trans (edgeSame (turned v) x y))
  have c := follow p q h a b
  have d : p.val.f=q.val.f := follow (turn p) (turn q) (tr p q h) b c
  have z : p.val.z=q.val.z := follow _ _ (tr _ _ (tr p q h)) c d
  apply nodesInj; simp [nodes,trace,a,b,c,d,z]
theorem edgeEquivalence (g : Geometry t) (p q : LiveRing t) : SameEdges p q ↔ SameRing p q := by
  refine ⟨?_,edgeSame⟩
  intro h
  have align (r : LiveRing t) (e : SameRing q r) (a : p.val.a=r.val.a) : SameRing p q := by
    have same : SameEdges p r := fun x y => (h x y).trans (edgeSame e x y)
    have k := (same _ _).mp (show usesEdge p p.val.a p.val.c from .inl (.inl ⟨rfl,rfl⟩))
    rw [a] at k
    rcases options r p.val.c k with b|b
    · rw [aligned p r same a b]; exact e.sym
    let R := back g r
    have u := ((((backed g r).trans (turned R)).trans (turned _)).trans (turned _)).trans (turned _)
    have m : SameEdges p (turn (turn (turn (turn R)))) := fun x y => (same x y).trans (edgeSame u x y)
    rw [aligned _ _ m a b]
    exact (e.trans u).sym
  have k := (h _ _).mp (show usesEdge p p.val.a p.val.c from .inl (.inl ⟨rfl,rfl⟩))
  have u := turned q
  have v := u.trans (turned _)
  have w := v.trans (turned _)
  have z := w.trans (turned _)
  rcases k with ((k|k)|(k|k)|(k|k)|(k|k)|(k|k))
  · exact align q (.refl _) k.1
  · exact align _ u k.1
  · exact align _ u k.1
  · exact align _ v k.1
  · exact align _ v k.1
  · exact align _ w k.1
  · exact align _ w k.1
  · exact align _ z k.1
  · exact align _ z k.1
  exact align q (.refl _) k.1
#print axioms edgeEquivalence
end Grid
