import ReferenceOwnerRadii

/-! The simple owner arm's bottleneck is a lower bound on the price of
any competing full reference walk, including walks through unreduced
parallel rows. Each cheaper full row has a replacement within the actual
reference MST that cannot cross the arm edge's fundamental partition. -/

noncomputable section

namespace UndirectedSSSP.ReferenceArmMinimax

open scoped NNReal
open TruncatedPrim (Graph Dart Walk tail head)
open MSTTreeBuilder (Named Good)
open ReferenceDetours (Host)
open ReferenceCorridors (EdgeId)
open ReferenceOwners (PaidRoute)
open ReferenceOwnerSeparation (Fundamental)
open OriginalOutput (OriginalWalk Incident)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

private abbrev reduced (out : Result) := HostReferencePairs.reduce out.reference.edges
private abbrev tagged (out : Result) := ReferenceMarkedForest.graph (reduced out)
private abbrev selected (out : Result) := ReferenceMarkedForest.unionIds out.first out.connected

private theorem named_selected {n m : Nat} {W : Type*} {g : Graph n m W}
    {full : List (Fin m)} {t : Named n m} (good : Good g full t) : t.ids⊆full := by
  induction good with
  | vertex => simp [Named.ids]
  | join _ _ d retained _ _ _ il ir =>
    intro i member
    rcases List.mem_cons.mp member with rfl | later
    · exact retained
    · rcases List.mem_append.mp later with l | r
      · exact il l
      · exact ir r

private theorem native_edge {out : Result} {a b : Host out} {j : EdgeId out}
    (row : (b,j)∈ReferenceOwners.adjacency out a) :
    j∈selected out ∧
      (((reduced out).get j).left=a ∧ ((reduced out).get j).right=b ∨
        ((reduced out).get j).left=b ∧ ((reduced out).get j).right=a) := by
  obtain ⟨w,retained,_⟩ := (ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp row
  obtain ⟨record,read,exactPrice,ends⟩ := w
  have eq : (reduced out).get j=record := Option.some.inj read
  refine ⟨named_selected out.tree.valid ((ReferenceOwners.uncut_iff out _).mp retained).1,?_⟩
  rwa [eq]

private theorem route_has_end {out : Result} {root x vs ids radius}
    (route : PaidRoute out root x vs ids radius) :
    x∈vs := by cases route <;> exact List.mem_cons_self

private theorem route_edges {out : Result} {root x vs ids radius}
    (route : PaidRoute out root x vs ids radius) {j : EdgeId out} (found : j∈ids) :
    j∈selected out ∧ ((reduced out).get j).left∈vs ∧ ((reduced out).get j).right∈vs := by
  induction route with
  | seed => contradiction
  | @step x y vs ids radius id prior edge fresh ih =>
    rcases List.mem_cons.mp found with rfl | old
    · obtain ⟨kept,ends⟩ := native_edge edge
      have left : x∈y::vs := List.mem_cons_of_mem _ (route_has_end prior)
      have right : y∈y::vs := List.mem_cons_self
      rcases ends with ⟨present,next⟩ | ⟨next,present⟩
      · exact ⟨kept,present.symm ▸ left,next.symm ▸ right⟩
      · exact ⟨kept,next.symm ▸ right,present.symm ▸ left⟩
    · obtain ⟨kept,left,right⟩ := ih old
      exact ⟨kept,List.mem_cons_of_mem _ left,List.mem_cons_of_mem _ right⟩

private theorem retained_constant {out : Result} {i j : EdgeId out}
    (part : Fundamental (tagged out) (selected out) i) {a b : Host out}
    (edge : (b,j)∈ReferenceOwners.adjacency out a) (other : j≠i) :
    part.side a=part.side b := by
  obtain ⟨kept,ends⟩ := native_edge edge
  have equal : part.side ((reduced out).get j).left=part.side ((reduced out).get j).right := by
    by_contra mismatch
    exact other (part.only _ kept mismatch)
  rcases ends with ⟨a0,b0⟩ | ⟨b0,a0⟩
  · exact a0 ▸ b0 ▸ equal
  · exact (a0 ▸ b0 ▸ equal).symm

private theorem visits_one_side {out : Result} {root x vs ids radius}
    (route : PaidRoute out root x vs ids radius) {i : EdgeId out}
    (part : Fundamental (tagged out) (selected out) i) (outside : i∉ids) :
    part.side root=part.side x := by
  induction route with
  | seed => rfl
  | @step x y vs ids radius id prior edge fresh ih =>
    exact (ih (fun h => outside (List.mem_cons_of_mem _ h))).trans
      (retained_constant part edge (fun same => outside (same ▸ List.mem_cons_self)))

private theorem path_separated {out : Result} {root x vs ids radius}
    (route : PaidRoute out root x vs ids radius) {i : EdgeId out}
    (part : Fundamental (tagged out) (selected out) i) (inside : i∈ids) :
    part.side root≠part.side x := by
  induction route with
  | seed => contradiction
  | @step a b vs priorIds radius id prior edge fresh ih =>
    have unused : id∉priorIds := by
      intro located
      obtain ⟨_,left,right⟩ := route_edges prior located
      rcases (native_edge edge).2 with ⟨_,b0⟩ | ⟨b0,_⟩
      · exact fresh (b0 ▸ right)
      · exact fresh (b0 ▸ left)
    rcases List.mem_cons.mp inside with same | older
    · subst i
      have fixed := visits_one_side prior part unused
      have separates : part.side a≠part.side b := by
        rcases (native_edge edge).2 with ⟨a0,b0⟩ | ⟨b0,a0⟩
        · exact a0 ▸ b0 ▸ part.separates
        · exact Ne.symm (a0 ▸ b0 ▸ part.separates)
      exact fun equal => separates (fixed.symm.trans equal)
    · have fixed := retained_constant part edge (fun eq => unused (eq.symm ▸ older))
      exact fun equal => ih older (equal.trans fixed.symm)

private theorem full_incidence_cheap {out : Result} {i : EdgeId out}
    (part : Fundamental (tagged out) (selected out) i)
    {id : ReferenceDetours.FullId out} {a b : Host out} {w : ℝ≥0}
    (row : Incident out.reference.graph id a w b)
    (cheap : w<((reduced out).get i).weight) :
    part.side a=part.side b := by
  obtain ⟨record,read,cost,ends⟩ := row
  have eq : out.reference.edges.get id=record := Option.some.inj read
  rw [←eq] at cost ends
  have replacement := ReferenceMarkedForest.full_reference_bottleneck out.reference.edges out.first out.connected id
  let noI := (selected out).filter (fun j => decide (j≠i))
  have path : Walk (tagged out) noI (out.reference.edges.get id).left (out.reference.edges.get id).right := by
    apply replacement.mono
    rintro x y ⟨d,member,source,target⟩
    obtain ⟨kept,threshold⟩ := Finset.mem_filter.mp member
    have noEq : d.1≠i := by
      intro same
      rw [same,cost] at threshold
      exact (not_le_of_gt cheap) threshold
    exact ⟨d,List.mem_filter.mpr ⟨List.mem_toFinset.mp kept,decide_eq_true_eq.mpr noEq⟩,source,target⟩
  have subset : noI⊆selected out := fun _ h => (List.mem_filter.mp h).1
  have absent : i∉noI := fun h => (decide_eq_true_eq.mp (List.mem_filter.mp h).2) rfl
  have one := part.constant subset absent path
  rcases ends with ⟨left,right⟩ | ⟨left,right⟩
  · exact left ▸ right ▸ one
  · exact (left ▸ right ▸ one).symm

private theorem full_walk_cheap {out : Result} {i : EdgeId out}
    (part : Fundamental (tagged out) (selected out) i) {x y : Host out} {w : ℝ≥0}
    (walk : OriginalWalk out.reference.graph x y w) (cheap : w<((reduced out).get i).weight) :
    part.side x=part.side y := by
  induction walk with
  | nil => rfl
  | @snoc a b length price id prior row ok ih =>
    have short : length<((reduced out).get i).weight := lt_of_le_of_lt (le_add_right le_rfl) cheap
    have light : price<((reduced out).get i).weight := lt_of_le_of_lt (le_add_left le_rfl) cheap
    exact (ih short).trans (full_incidence_cheap part row light)

private theorem radius_of_prices {out : Result} {root x vs ids radius}
    (route : PaidRoute out root x vs ids radius) {bound : ℝ≥0}
    (label : ∀ {i : EdgeId out}, i∈ids → ((reduced out).get i).weight≤bound) :
    radius≤bound := by
  induction route with
  | seed => exact zero_le
  | @step y z vs ids r id prior edge fresh ih =>
    exact max_le (ih (fun used => label (List.mem_cons_of_mem _ used))) (label List.mem_cons_self)

/-- Every full reference walk between the same real sites pays at least the
bottleneck of the simple retained owner arm. -/
theorem route_radius_le (out : Result) {root x vs ids radius}
    (route : PaidRoute out root x vs ids radius) {bound : ℝ≥0}
    (walk : OriginalWalk out.reference.graph root x bound) : radius≤bound := by
  have label {i : EdgeId out} (used : i∈ids) : ((reduced out).get i).weight≤bound := by
    by_contra! cheap
    have kept := (route_edges route used).1
    obtain ⟨part⟩ := ReferenceOwnerSeparation.fundamental (tagged out) (selected out)
      (fun j h => (ReferenceMarkedForest.union_fixed out.first out.connected j).mp h) kept
    exact path_separated route part used (full_walk_cheap part walk cheap)
  exact radius_of_prices route label

theorem recovered_radius_le (out : Result) {x : Host out} {item : ReferenceOwners.Item out}
    (read : (ReferenceOwners.recover out).get x=some item) {bound : ℝ≥0}
    (walk : OriginalWalk out.reference.graph (ReferenceDetours.pivotHost out item.arm.owner) x bound) :
    item.radius≤bound := by
  obtain ⟨vs,ids,route⟩ := ReferenceOwners.recovered_paid_route out read
  exact route_radius_le out route walk

end UndirectedSSSP.ReferenceArmMinimax
