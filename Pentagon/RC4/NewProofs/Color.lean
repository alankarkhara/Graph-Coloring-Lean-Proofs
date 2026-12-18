import Join
namespace Red
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
def accepts (w : L) (id : Nat) :=
  let c := Wide.pool id
  labels.all fun i => (decide (c[i]! < 3)) &&
    ((adj i).all fun j => c[i]! != c[j]!) &&
    (decide (6 ≤ i) || c[i]! != w[i]!)
theorem tableOK : ((Wide.words 6).zip Wide.picks).all
    (fun p => p.2.any (accepts p.1)) = true := by native_decide
theorem extendsWord (w : Nat → Fin 3) :
    ∃ c : Nat → Nat, ∀ i ∈ labels, c i < 3 ∧
      (∀ j ∈ adj i, c i ≠ c j) ∧ (i<6 → c i ≠ (w i).val) := by
  let u := (List.range 6).map fun i => (w i).val
  have h : u ∈ Wide.words 6 := by
    have t := Wide.covers u (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact (w i).isLt)
    simpa [u] using t
  obtain ⟨ids,z⟩ := Wide.paired _ Wide.picks (Wide.cases729.1.trans Wide.cases729.2.1.symm) u h
  obtain ⟨id,_,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp tableOK _ z)
  refine ⟨fun i => (Wide.pool id)[i]!,?_⟩
  intro i hi
  have p := List.all_eq_true.mp ok i hi
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne] at p
  refine ⟨p.1.1,p.1.2,?_⟩
  intro k
  have eq : u[i]! = (w i).val := by
    have hi' : i < u.length := by simpa [u]
    rw [getElem!_def,List.getElem?_eq_getElem hi']
    simp [u]
  rw [←eq]
  exact p.2.resolve_left (by omega)
variable {g : Graph} {A S T : L}
abbrev Color := Nat → Fin 3
def Proper (g : Graph) (S : L) (c : Color) := ∀ x ∈ S, ∀ y ∈ S, y ∈ g.nb x → c x ≠ c y
theorem inject {f : Nat → Nat} {l : L} (nd : (l.map f).Nodup)
    {x y : Nat} (hx : x ∈ l) (hy : y ∈ l) (e : f x=f y) : x=y := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hx with rfl|u <;> rcases List.mem_cons.mp hy with rfl|v
    · rfl
    · exact False.elim (n (List.mem_map.mpr ⟨_,v,e.symm⟩))
    · exact False.elim (n (List.mem_map.mpr ⟨_,u,e⟩))
    · exact ih d u v
theorem copyColor (a : Block g A) (c : Color) :
    ∃ d : Color, Proper g A d ∧ (∀ x ∈ A, ∀ y ∈ g.nb x, y ∉ A → d x ≠ c y) := by
  let w : Nat → Fin 3 := fun i => c ((diff (g.nb (a.f i)) A).headD 0)
  obtain ⟨r,hr⟩ := extendsWord w
  have pre (x : Nat) (h : x ∈ A) : ∃ i, i ∈ labels ∧ a.f i=x :=
    List.mem_map.mp (a.image ▸ h : x ∈ labels.map a.f)
  let ix : Nat → Nat := fun x => if h : x ∈ A then Classical.choose (pre x h) else 0
  let d : Color := fun x => ⟨r (ix x) % 3, Nat.mod_lt _ (by decide)⟩
  have atI (i : Nat) (hi : i ∈ labels) : (d (a.f i)).val = r i := by
    have mem : a.f i ∈ A := (congrArg (fun l : L => a.f i ∈ l) a.image).mpr (List.mem_map.mpr ⟨i,hi,rfl⟩)
    have m := Classical.choose_spec (pre _ mem)
    have nd := a.nd
    rw [a.image] at nd
    have eq : ix (a.f i)=i := by
      simp only [ix,dif_pos mem]
      exact inject nd m.1 hi m.2
    exact (congrArg (fun j => r j % 3) eq).trans (Nat.mod_eq_of_lt (hr i hi).1)
  refine ⟨d,?_,?_⟩
  · intro x hx y hy edge eq
    obtain ⟨i,hi,rfl⟩ := pre x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((a.rows i hi).mem_iff.mp (memI.mpr ⟨edge,hy⟩))
    exact (hr i hi).2.1 j hj ((atI i hi).symm.trans ((congrArg Fin.val eq).trans (atI j (adjMem hi hj))))
  · intro x hx y edge hy eq
    obtain ⟨i,hi,rfl⟩ := pre x hx
    have m : y ∈ diff (g.nb (a.f i)) A := memD.mpr ⟨edge,hy⟩
    have k := splitLen (g.nb (a.f i)) A
    rw [(a.rows i hi).length_eq,List.length_map] at k
    have := g.four (a.f i)
    have := List.length_pos_of_mem m
    obtain ⟨lo,_,p⟩ := deg i hi
    obtain ⟨z,hz⟩ := List.length_eq_one.mp (show (diff (g.nb (a.f i)) A).length = 1 by omega)
    rw [hz] at m
    have hw : w i = c y := by simp [w,hz,List.eq_of_mem_singleton m]
    apply (hr i hi).2.2 (by omega)
    rw [hw,←atI i hi,eq]
theorem choose3 (c : Color) (l : L) (h : l.length ≤ 2) :
    ∃ b : Fin 3, ∀ y ∈ l, b ≠ c y := by
  have p : ∀ i j : Fin 3, ∃ b : Fin 3, b ≠ i ∧ b ≠ j := by
    intro i j
    by_cases h : 0 ≠ i ∧ 0 ≠ j
    · exact ⟨0,h⟩
    by_cases k : 1 ≠ i ∧ 1 ≠ j
    · exact ⟨1,k⟩
    exact ⟨2,by omega⟩
  match l with
  | [] => exact ⟨0,by simp⟩
  | [x] =>
    obtain ⟨b,hb,_⟩ := p (c x) 0
    exact ⟨b,by simpa⟩
  | [x,y] =>
    obtain ⟨b,hb,hc⟩ := p (c x) (c y)
    exact ⟨b,by simp [hb,hc]⟩
  | _::_::_::_ => simp at h
theorem localColor (e : Eligible g S A) (c : Color) :
    ∃ d : Color, Proper g A d ∧ (∀ x ∈ A, ∀ y ∈ g.nb x, y ∈ S → y ∉ A → d x ≠ c y) := by
  cases e with
  | one x h =>
    obtain ⟨b,k⟩ := choose3 c _ h
    refine ⟨fun _ => b,?_,?_⟩
    · intro i hi j hj edge
      rw [List.eq_of_mem_singleton hi,List.eq_of_mem_singleton hj] at edge
      exact False.elim (g.loop x edge)
    · intro i hi y edge hy _
      rw [List.eq_of_mem_singleton hi] at edge
      exact k y (memI.mpr ⟨edge,hy⟩)
  | block a =>
    obtain ⟨d,h,k⟩ := copyColor a c
    exact ⟨d,h,fun x hx y hy _ => k x hx y hy⟩
theorem restore (s : Step g S T) (c : Color) (h : Proper g T c) :
    ∃ d : Color, Proper g S d ∧ ∀ x ∈ T, d x = c x := by
  cases s with
  | del A _ e =>
    obtain ⟨d,hd,k⟩ := localColor e c
    refine ⟨fun x => if x ∈ A then d x else c x,?_,fun x hx => if_neg (memD.mp hx).2⟩
    intro x hx y hy edge
    by_cases u : x ∈ A <;> by_cases v : y ∈ A <;> simp only [u,v,if_true,if_false]
    · exact hd x u y v edge
    · exact k x u y edge hy v
    · exact Ne.symm (k y v x (g.sym x y edge) hx u)
    · exact h x (memD.mpr ⟨hx,u⟩) y (memD.mpr ⟨hy,v⟩) edge
theorem Path.sub (p : Path g S T) : T ⊆ S := by
  induction p with
  | refl => exact fun _ h => h
  | next s _ ih => cases s; exact fun _ h => (memD.mp (ih h)).1
theorem extension (p : Path g S T) (c : Color) (h : Proper g T c) :
    ∃ d : Color, Proper g S d ∧ ∀ x ∈ T, d x = c x := by
  induction p with
  | refl => exact ⟨_,h,fun _ _ => rfl⟩
  | next s p ih =>
    obtain ⟨a,ha,ea⟩ := ih h
    obtain ⟨d,hd,ed⟩ := restore s a ha
    exact ⟨d,hd,fun x hx => (ed x (p.sub hx)).trans (ea x hx)⟩
theorem canonical (g : Graph) (S : L) :
    ∃ T, Ends g S T ∧ (∀ U, Ends g S U → U=T) ∧
      (∀ c, Proper g T c → ∃ d, Proper g S d ∧ ∀ x ∈ T, d x=c x) ∧
      ((∃ c, Proper g S c) ↔ ∃ c, Proper g T c) := by
  obtain ⟨T,p,t⟩ := existsEnd g S
  refine ⟨T,⟨p,t⟩,fun _ e => unique e ⟨p,t⟩,extension p,?_,?_⟩
  · rintro ⟨c,h⟩
    exact ⟨c,fun x hx y hy => h x (p.sub hx) y (p.sub hy)⟩
  · rintro ⟨c,h⟩
    obtain ⟨d,k,_⟩ := extension p c h
    exact ⟨d,k⟩
#print axioms canonical
end Red
