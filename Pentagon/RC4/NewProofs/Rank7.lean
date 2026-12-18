import Basis7
namespace Matrix7
open Grid Grid.Seams Node
set_option maxHeartbeats 2000000
def coord (e : Node × Node) : Row := fun w => w e.1 e.2
theorem axesIndependent (es : List (Node × Node)) (nd : es.Nodup)
    (rev : ∀ e ∈ es, (e.2,e.1) ∉ es) : independent (es.map coord) := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have h := rev e (by simp)
    let w : Form := fun x y => (if (x,y)=e then 1 else 0) - (if (y,x)=e then 1 else 0)
    refine ⟨⟨w,?_,?_,?_⟩,ih d (fun z m p => rev z (by simp [m]) (by simp [p]))⟩
    · intro x y; exact (Int.neg_sub _ _).symm
    · have ne : (e.2,e.1)≠e := fun q => h (by rw [q]; simp)
      simp [coord,w,ne]
    intro f m
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp m
    have u : z≠e := by intro g; subst z; contradiction
    have r : (z.2,z.1)≠e := by intro g; exact rev z (by simp [k]) (by rw [g]; simp)
    simp [coord,w,r,u]
variable {t : Nat}
theorem fullSize (ht : 0<t) (l : List Row) (ll : LinearList l) (il : independent l)
    (h : ∀ w, anti w → (zero l w ↔ vanish t w)) :
    l.length=2*(198*(t*t)+240*t+53) := by
  obtain ⟨es,d,k,r,m⟩ := edgeCount t ht
  have a : LinearList (es.map coord) := by
    intro f u
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp u
    exact fun _ _ => ⟨rfl,rfl⟩
  have e (w : Form) (sk : anti w) : zero (es.map coord) w ↔ vanish t w := by
    constructor
    · intro z x y u v adj
      rcases (m x y).mp ⟨u,v,adj⟩ with p|p
      · exact z _ (List.mem_map.mpr ⟨_,p,rfl⟩)
      have q : w y x%3=0 := z _ (List.mem_map.mpr ⟨_,p,rfl⟩)
      have := sk x y
      omega
    intro z f hf
    obtain ⟨⟨x,y⟩,p,rfl⟩ := List.mem_map.mp hf
    obtain ⟨u,v,j⟩ := (m x y).mpr (.inl p)
    exact z x y u v j
  have u := compareLength l _ ll a il (fun w s u => (h w s).mpr ((e w s).mp u))
  have v := compareLength _ l a ll (axesIndependent es d r) (fun w s u => (e w s).mpr ((h w s).mp u))
  rw [List.length_map] at u v
  omega
theorem dimension (t : Nat) (ht : 0<t) :
    ∃ l : List (LiveRing t), l.length=(vertices t).length+1 ∧ independent (l.map circ) ∧
    (∀ f ∈ l.map circ, cycle t f) ∧ ∀ f, cycle t f → span (l.map circ) f := by
  have g := geometry t ht
  obtain ⟨l,i,k,z,b⟩ := basisExists t
  obtain ⟨f,hf⟩ := pathRows g
  let xs := (vertices t).erase root
  have rootIn : root ∈ vertices t := (g.complete _).mpr ⟨by omega,by omega⟩
  have cover (x : Node) (hx : liveN t x) (ne : x≠root) : x ∈ xs :=
    (List.mem_erase_of_ne ne).mpr ((g.complete _).mpr hx)
  have lv (x : Node) (hx : x ∈ xs) : liveN t x ∧ x≠root := by
    have ne : x≠root := by intro e; subst x; exact g.nodup.not_mem_erase hx
    exact ⟨(g.complete _).mp ((List.mem_erase_of_ne ne).mp hx),ne⟩
  have ind := augment f hf l i xs (g.nodup.erase _) lv
  have lin : LinearList (xs.map f ++ l.map circ) := by
    intro a ha
    rcases List.mem_append.mp ha with m|m
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      exact (hf x (lv x hx).1).1
    exact k a m
  have size := fullSize ht _ lin ind (by
    intro w sk
    constructor
    · intro zeroAll x y hx hy e
      obtain ⟨p,fit⟩ := z w sk (fun a m => zeroAll a (List.mem_append.mpr (.inr m)))
      have same (j : Node) (hj : liveN t j) : (p j-p root)%3=0 := by
        by_cases ne : j=root
        · rw [ne]; simp
        have val := zeroAll (f j) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,cover j hj ne,rfl⟩)))
        have := (hf j hj).2 w p fit
        omega
      have := same x hx
      have := same y hy
      have := fit x y hx hy e
      omega
    intro hv a ha
    rcases List.mem_append.mp ha with m|m
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      have fit : FitsAll t w (fun _ => 0) := by simpa [FitsAll,vanish] using hv
      simpa using (hf x (lv x hx).1).2 _ _ fit
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
    exact (rowCycle p).2.1 w sk hv)
  have eq : xs.length=(vertices t).length-1 := List.length_erase_of_mem rootIn
  rw [List.length_append,List.length_map,List.length_map] at size
  have n := g.order
  refine ⟨l,by omega,i,?_,b⟩
  intro a ha
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
  exact rowCycle p
#print axioms dimension
end Matrix7
