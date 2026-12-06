import NearGraph

/-! Transfer of the actual nearest-mark data and assignment of integer strict
atoms to the original graph's additive-nearest-mark problem. -/
namespace UndirectedSSSP.NearGraph
open UndirectedSSSP.MarkTree
open UndirectedSSSP.TreeUpper (W Route)
open UndirectedSSSP.Bottleneck (Below Path)
open UndirectedSSSP.ThresholdCalendar (SeedPath)
open Relation (ReflTransGen)

noncomputable section

private def cap {n : Nat} : List (Kruskal.Edge (Fin n) W) → W
  | [] => 0
  | e::es => max e.cost (cap es)

private theorem bounded {n : Nat} (es : List (Kruskal.Edge (Fin n) W)) (e) (mem : e ∈ es) : e.cost ≤ cap es := by
  induction es with
  | nil => cases mem
  | cons f es ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact le_max_left _ _
    · exact (ih later).trans (le_max_right _ _)

private theorem linked_stream {n : Nat} (s : Kruskal.State (Fin n) W) (es : List (Kruskal.Edge (Fin n) W))
    (a : W) (bound : ∀ e ∈ es, e.cost ≤ a) (h : Kruskal.Linked a s) : Kruskal.Linked a (Kruskal.run s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => apply ih _ (fun f hf => bound _ (List.mem_cons_of_mem _ hf)) (Kruskal.accept_linked e h (bound e List.mem_cons_self))

/-- The integer union program computes precisely connectivity in the given
stream. Both directions continue to hold for arbitrary stream order. -/
theorem same_component {n : Nat} (es : List (Kruskal.Edge (Fin n) W)) (x y : Fin n) :
    components es x = components es y ↔ Path (fun i j => ∃ w, Kruskal.edges es i w j) x y := by
  constructor
  · intro names
    have p := linked_stream Kruskal.empty es (cap es) (bounded es) (Kruskal.linked_empty _) x y names
    apply p.mono
    rintro i j ⟨w,inc,_⟩
    refine ⟨w,Kruskal.lift_edges (fun {f} hf => ?_) inc⟩
    rcases Kruskal.run_origin Kruskal.empty es f hf with impossible | original
    · exact False.elim (List.not_mem_nil impossible)
    · exact original
  · intro p
    induction p with
    | nil => rfl
    | cons step _ ih => obtain ⟨w,e⟩ := step; exact (components_join e).trans ih

theorem level_at_mark {g : MarkTree.Tree W} (hasMark : ∃ q : Site g, mark q)
    {x : V g} (mx : marked g x) : level g x = 0 :=
  le_antisymm ((tree_minimax g hasMark x 0).mpr ⟨x,mx,.nil _⟩) zero_le

theorem upper_at_mark {g : MarkTree.Tree W} (hasMark : ∃ q : Site g, mark q)
    {x : V g} (mx : marked g x) : upper g x = 0 := by
  obtain ⟨_,U,_,hU,_,_,_,_,least⟩ := TreeUpper.attained_pair ((number g).symm x) hasMark
  have le := least ((number g).symm x) mx
  simpa [upper,hU] using (le_antisymm (by simpa using le) (zero_le : 0 ≤ U))

theorem plateau_step {g : MarkTree.Tree W} {es : List (E g)} (mst : MSTInput g es)
    (hasMark : ∃ q : Site g, mark q) {x y : V g} {w : W}
    (edge : Kruskal.edges (light (level g) es) x w y) :
    level g x = level g y ∧ w < level g x := by
  obtain ⟨e,short⟩ := light_spec.mp edge
  have mm := original_minimax mst hasMark
  rcases lt_max_iff.mp short with left | right
  · exact ⟨(Bottleneck.edge_plateau (edge := Kruskal.edges es) (b := level g)
      (fun h => Kruskal.reverse_incidence h) mm e left).symm,left⟩
  · have eq := Bottleneck.edge_plateau (edge := Kruskal.edges es) (b := level g)
      (fun h => Kruskal.reverse_incidence h) mm (Kruskal.reverse_incidence e) right
    exact ⟨eq,right.trans_eq eq.symm⟩

private theorem tree_symm {g : MarkTree.Tree W} {x y : V g} {w : W} (e : treeEdge g x w y) : treeEdge g y w x := by
  have reverse : ∀ {g : MarkTree.Tree W} {i j : Site g} {v}, TreeUpper.Edge i v j → TreeUpper.Edge j v i := by
    intro g i j v e
    induction e with
    | left _ ih => exact ih.left
    | right _ ih => exact ih.right
    | forward => exact .backward _ _ _
    | backward => exact .forward _ _ _
  exact reverse e

private def surviving {g : MarkTree.Tree W} (x y : V g) := (∃ w, treeEdge g x w y) ∧ ¬marked g x ∧ ¬marked g y

/-- Every retained original edge expands into a path in the original input
spanning tree with all marked vertices removed. -/
theorem retained_in_deletion {g : MarkTree.Tree W} {es : List (E g)} (mst : MSTInput g es)
    (hasMark : ∃ q : Site g, mark q) {x y : V g} {w : W}
    (e : Kruskal.edges (light (level g) es) x w y) : Path (@surviving g) x y := by
  obtain ⟨_,short⟩ := plateau_step mst hasMark e
  have pos : 0 < level g x := lt_of_le_of_lt zero_le short
  have p := Bottleneck.strict_component (edge := Kruskal.edges es) (tree := treeEdge g)
    (b := level g) (fun h => tree_symm h) (tree_minimax g hasMark) mst.replacement (light_spec.mp e).1 short
  apply p.mono
  rintro i j ⟨hi,hj,v,inc,_⟩
  refine ⟨⟨v,inc⟩,?_,?_⟩
  · intro mi; exact pos.ne' (hi.symm.trans (level_at_mark hasMark mi))
  · intro mj; exact pos.ne' (hj.symm.trans (level_at_mark hasMark mj))

def members {g : MarkTree.Tree W} (es : List (E g)) (x : V g) : Finset (V g) :=
  Finset.univ.filter (fun y => atom es x = atom es y)

/-- The actual strict atom returned by the algorithm has at most k original
vertices at every positive level. The premise measures tree deletion only. -/
theorem atom_card {g : MarkTree.Tree W} {es : List (E g)} (mst : MSTInput g es)
    (hasMark : ∃ q : Site g, mark q) {k : Nat} (small : NearestMarks.BranchesSmall g k)
    (x : V g) (pos : 0 < level g x) : (members es x).card ≤ k := by
  classical
  have unmarked : ¬marked g x := fun mx => pos.ne' (level_at_mark hasMark mx)
  let f := (number g).symm
  have sub : (members es x).image f ⊆ NearestMarks.deleted (f x) := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    have hp := (same_component (light (level g) es) x y).mp (Finset.mem_filter.mp hy).2
    have p := hp.replace (fun ⟨_,e⟩ => retained_in_deletion mst hasMark e)
    have lift : ∀ {a b : V g}, Path (@surviving g) a b →
      ReflTransGen (fun i j : Site g => (∃ w,TreeUpper.Edge i w j) ∧ ¬mark i ∧ ¬mark j) (f a) (f b) := by
      intro a b path
      induction path with
      | nil => exact .refl
      | cons edge _ ih => exact .head edge ih
    have terminal : ∀ {a b : V g}, Path (@surviving g) a b → ¬marked g a → ¬marked g b := by
      intro a b path
      induction path with
      | nil => exact id
      | cons edge _ ih => exact fun _ => ih edge.2.2
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (NearestMarks.sites_complete _),terminal p unmarked,lift p⟩
  rw [←Finset.card_image_of_injective (members es x) f.injective]
  exact (Finset.card_le_card sub).trans (small (f x) unmarked)

/-- An attained walk from an actual marked original input vertex. -/
def MarkPath {g : MarkTree.Tree W} (es : List (E g)) (x : V g) (p : W) : Prop :=
  ∃ q, marked g q ∧ ∃ n, Route (Kruskal.edges es) q x n p

theorem upper_attained {g : MarkTree.Tree W} {es : List (E g)} (mst : MSTInput g es)
    (hasMark : ∃ q : Site g, mark q) (x : V g) : MarkPath es x (upper g x) := by
  obtain ⟨_,U,_,hU,_,_,_,⟨q,mq,hq⟩,_⟩ := TreeUpper.attained_pair ((number g).symm x) hasMark
  obtain ⟨n,p⟩ := TreeUpper.distance_attained q ((number g).symm x)
  have path := p.lift (number g) (fun {_ _ _} edge => mst.included (by simpa [treeEdge] using edge))
  refine ⟨number g q,by simpa [marked] using mq,n,?_⟩
  simpa [upper,hU,TreeUpper.distance_symm q _,hq] using path

private theorem seed_extend {g : MarkTree.Tree W} {es : List (E g)} {x y : V g} {n : Nat} {s : W}
    (route : Route (Kruskal.edges es) x y n s) {start : W} (p : SeedPath (adj es) (upper g) x start) :
    SeedPath (adj es) (upper g) y (start+s) := by
  induction route generalizing start with
  | nil => simpa using p
  | cons e _ ih => simpa [add_assoc] using ih (.step p (adj_spec.mpr e))

/-- The finite seed bank is exactly equivalent to starting at the actual
marked input vertices with price zero, including all parallel-route ties. -/
theorem seed_iff_marked {g : MarkTree.Tree W} {es : List (E g)} (mst : MSTInput g es)
    (hasMark : ∃ q : Site g, mark q) {x : V g} {p : W} :
    SeedPath (adj es) (upper g) x p ↔ MarkPath es x p := by
  constructor
  · intro path
    induction path with
    | start v => exact upper_attained mst hasMark v
    | arrival impossible => exact impossible.elim
    | @step a s c w _ edge ih =>
      obtain ⟨q,mq,n,route⟩ := ih
      exact ⟨q,mq,_,by simpa using route.append (.cons (adj_spec.mp edge) (.nil c))⟩
  · rintro ⟨q,mq,n,route⟩
    simpa [upper_at_mark hasMark mq] using seed_extend route (.start q)

private theorem route_below {g : MarkTree.Tree W} {es : List (E g)} {x y : V g} {n : Nat} {s : W}
    (r : Route (Kruskal.edges es) x y n s) : Path (Below (Kruskal.edges es) s) x y := by
  induction r with
  | nil => exact .nil _
  | @cons x w y z n s e _ ih =>
    exact .cons ⟨w,e,le_add_of_nonneg_right zero_le⟩
      (ih.mono (fun ⟨v,edge,le⟩ => ⟨v,edge,le.trans (le_add_of_nonneg_left zero_le)⟩))

theorem bottleneck_lower {g : MarkTree.Tree W} {es : List (E g)} (mst : MSTInput g es)
    (hasMark : ∃ q : Site g, mark q) {x : V g} {s : W} (p : MarkPath es x s) : level g x ≤ s := by
  obtain ⟨q,mq,n,route⟩ := p
  exact (original_minimax mst hasMark x s).mpr ⟨q,mq,Kruskal.reverse_path
    (fun ⟨w,e,le⟩ => ⟨w,Kruskal.reverse_incidence e,le⟩) (route_below route)⟩

/-- The reference numeric target used by the scheduled executable lies in
its genuine precomputed interval on every original input vertex. -/
theorem reference_enclosed {g : MarkTree.Tree W} {es : List (E g)} (mst : MSTInput g es)
    (hasMark : ∃ q : Site g, mark q) (x : V g) :
    level g x ≤ MultiBox.reference (adj es) (upper g) x ∧
      MultiBox.reference (adj es) (upper g) x ≤ upper g x := by
  let d := MultiBox.reference (adj es) (upper g)
  have metric := MultiBox.reference_metric (adj es) (upper g)
  refine ⟨?_,metric.seedLower x⟩
  have reached : ∀ {v}, MultiBox.TightPath (adj es) (upper g) d v →
      ∃ s, SeedPath (adj es) (upper g) v s ∧ s ≤ d v := by
    intro v path
    induction path with
    | start h => exact ⟨_,.start _,h⟩
    | step _ edge h ih => obtain ⟨s,p,hs⟩ := ih; exact ⟨_,.step p edge,(add_le_add hs (le_refl _)).trans h⟩
  obtain ⟨s,p,h⟩ := reached (metric.attained x)
  exact (bottleneck_lower mst hasMark ((seed_iff_marked mst hasMark).mp p)).trans h

end
end UndirectedSSSP.NearGraph
