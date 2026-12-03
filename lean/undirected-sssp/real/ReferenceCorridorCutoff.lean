import ReferenceRadialNamed
import ReferenceOwnerRadii

/-! The true coarse cut cannot pass the radial test. The fundamental
partition of an emitted cut separates the two recovered owners and is a
numerical barrier for every full reference row. -/

noncomputable section

namespace UndirectedSSSP.ReferenceCorridorCutoff

open scoped NNReal
open ReferenceDetours (Host FullId Barrier)
open ReferenceOwnerSeparation (Fundamental)
open TruncatedPrim (Walk Dart tail head)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

private abbrev reduced (out : Result) := HostReferencePairs.reduce out.reference.edges
private abbrev tagged (out : Result) := ReferenceMarkedForest.graph (reduced out)
private abbrev selected (out : Result) := ReferenceMarkedForest.unionIds out.first out.connected

private theorem subset_named {n m : Nat} {W : Type*} {g : TruncatedPrim.Graph n m W}
    {ids : List (Fin m)} {t : MSTTreeBuilder.Named n m} (valid : MSTTreeBuilder.Good g ids t) : t.ids⊆ids := by
  induction valid with
  | vertex => simp [MSTTreeBuilder.Named.ids]
  | join _ _ d keep _ _ _ il ir =>
    intro i found
    rcases List.mem_cons.mp found with rfl | more
    · exact keep
    · rcases List.mem_append.mp more with inL | inR
      · exact il inL
      · exact ir inR

private theorem reference_row_pays (out : Result) {j : ReferenceCorridors.EdgeId out}
    (part : Fundamental (tagged out) (selected out) j) (i : FullId out)
    (cross : part.side (out.reference.edges.get i).left≠part.side (out.reference.edges.get i).right) :
    ((reduced out).get j).weight≤(out.reference.edges.get i).weight := by
  by_contra! short
  let live := (selected out).filter (fun id => decide (id≠j))
  have candidate := ReferenceMarkedForest.full_reference_bottleneck out.reference.edges out.first out.connected i
  have route : Walk (tagged out) live (out.reference.edges.get i).left (out.reference.edges.get i).right := by
    apply candidate.mono
    rintro x y ⟨dart,member,src,dst⟩
    obtain ⟨kept,cheap⟩ := Finset.mem_filter.mp member
    have different : dart.1≠j := fun same => (not_le_of_gt short) (same ▸ cheap)
    exact ⟨dart,List.mem_filter.mpr ⟨List.mem_toFinset.mp kept,decide_eq_true_eq.mpr different⟩,src,dst⟩
  have subset : live⊆selected out := fun _ h => (List.mem_filter.mp h).1
  have absent : j∉live := fun h => (decide_eq_true_eq.mp (List.mem_filter.mp h).2) rfl
  exact cross (part.constant subset absent route)

private def sideOf {out : Result} {id : ReferenceCorridors.EdgeId out}
    (part : Fundamental (tagged out) (selected out) id) : Finset (Host out) :=
  Finset.univ.filter (fun x => part.side x=true)

private theorem on_side {out : Result} {id : ReferenceCorridors.EdgeId out}
    (part : Fundamental (tagged out) (selected out) id) (x : Host out) :
    x∈sideOf part ↔ part.side x=true := by simp [sideOf]

private def cut_numerical (out : Result) {c} (part : Fundamental (tagged out) (selected out) c.edge.1) :
    Barrier out c := by
  let side := sideOf part
  have chosen := part.separates
  change part.side ((reduced out).get c.edge.1).left≠part.side ((reduced out).get c.edge.1).right at chosen
  refine ⟨side,?_,?_,?_⟩
  · simp only [side,on_side]
    cases l : part.side ((reduced out).get c.edge.1).left <;>
      cases r : part.side ((reduced out).get c.edge.1).right <;> simp_all
  · intro i left right
    apply reference_row_pays out part i
    exact fun eq => right ((on_side part _).mpr (eq ▸ (on_side part _).mp left))
  · intro i right left
    apply reference_row_pays out part i
    exact fun eq => left ((on_side part _).mpr (eq.symm ▸ (on_side part _).mp right))

private theorem arm_read_owner (out : Result) {x : Host out} {item : ReferenceOwners.Item out}
    (got : (ReferenceOwners.recover out).get x=some item) :
    (ReferenceOwnerCoverage.arm out x).owner=item.arm.owner := by
  have symbolic := ReferenceOwnerCoverage.read_arm out x
  unfold ReferenceOwners.arms at symbolic
  split at symbolic <;> rename_i known
  · have unequal : (some item : Option (ReferenceOwners.Item out))≠none := by simp
    exact (unequal (got.symm.trans known)).elim
  · have exactItem := Option.some.inj (known.symm.trans got)
    subst item
    have typed := Option.some.inj symbolic
    rw [←typed]
    have site := ReferenceOwners.recover_indexed out known
    cases site
    rfl

private theorem full_cut_detour (out : Result) (positive : ∀ i,0<(es i).cost) {cut}
    (emitted : cut∈ReferenceCorridors.compile out) :
    ReferenceCorridors.price out cut.edge≤
      (ReferenceDetourIndex.price out positive).get (ReferenceCorridors.fullId out cut.edge.1) := by
  let id := ReferenceCorridors.fullId out cut.edge.1
  let e := out.reference.edges.get id
  let d := cut.edge
  have chosen : d.1∈selected out := ReferenceDetours.corridor_kept out emitted
  obtain ⟨part⟩ := ReferenceOwnerSeparation.fundamental (tagged out) (selected out)
    (fun i h => (ReferenceMarkedForest.union_fixed out.first out.connected i).mp h) chosen
  let barrier : Barrier out cut := cut_numerical out part
  obtain ⟨left,right,readLeft,readRight,ownerLeft,ownerRight,_,_⟩ :=
    ReferenceOwnerRadii.cut_radii out emitted
  have exactLeft : ReferenceDetours.pivotHost out (ReferenceOwnerCoverage.arm out (tail (tagged out) d)).owner=cut.upper :=
    (congrArg (ReferenceDetours.pivotHost out) (arm_read_owner out readLeft)).trans ownerLeft
  have exactRight : ReferenceDetours.pivotHost out (ReferenceOwnerCoverage.arm out (head (tagged out) d)).owner=cut.lower :=
    (congrArg (ReferenceDetours.pivotHost out) (arm_read_owner out readRight)).trans ownerRight
  have basic := HostReferencePairs.reduced_row out.reference.edges d.1
  change (reduced out).get d.1=e at basic
  have directions : e.left=tail (tagged out) d ∧ e.right=head (tagged out) d ∨
      e.left=head (tagged out) d ∧ e.right=tail (tagged out) d := by
    have left : ((tagged out).edge d.1).x=e.left := congrArg OriginalOutput.Edge.left basic
    have right : ((tagged out).edge d.1).y=e.right := congrArg OriginalOutput.Edge.right basic
    cases turned : d.2
    · exact .inl ⟨by simp [tail,turned,left],by simp [head,turned,right]⟩
    · exact .inr ⟨by simp [head,turned,left],by simp [tail,turned,right]⟩
  have subset : ReferenceOwners.uncut out⊆selected out :=
    fun i h => subset_named out.tree.valid ((ReferenceOwners.uncut_iff out i).mp h).1
  have absent : d.1∉ReferenceOwners.uncut out := by
    intro h
    apply ((ReferenceOwners.uncut_iff out d.1).mp h).2
    exact List.mem_map.mpr ⟨cut,emitted,rfl⟩
  have expand : ReferenceOwnerCoverage.belowCut out cut⊆ReferenceOwners.uncut out :=
    fun i h => (List.mem_filter.mp h).1
  obtain ⟨_,_,walkLeft,walkRight⟩ := ReferenceOwnerCoverage.cut_retained_walks out emitted
  have leftColor := part.constant subset absent (TruncatedPrim.widen expand walkLeft)
  have rightColor := part.constant subset absent (TruncatedPrim.widen expand walkRight)
  have apart : part.side cut.upper≠part.side cut.lower := by
    have edgeApart : part.side (tail (tagged out) d)≠part.side (head (tagged out) d) := by
      cases turned : d.2
      · simpa only [tail,head,turned,Bool.false_eq_true,ite_false] using part.separates
      · simpa only [tail,head,turned,ite_true] using Ne.symm part.separates
    exact fun equal => edgeApart ((leftColor.symm.trans equal).trans rightColor)
  have distinct : (ReferenceOwnerCoverage.arm out e.left).owner≠(ReferenceOwnerCoverage.arm out e.right).owner := by
    intro same
    have ePivot := congrArg (ReferenceDetours.pivotHost out) same
    rcases directions with ⟨l,r⟩ | ⟨r,l⟩
    · rw [l,r,exactLeft,exactRight] at ePivot
      exact apart (congrArg part.side ePivot)
    · rw [r,l,exactRight,exactLeft] at ePivot
      exact apart (congrArg part.side ePivot.symm)
  obtain ⟨slot,_,_,_,w,walk,short⟩ := (ReferenceDetourIndex.price_exact out positive id).2 distinct
  have between : OriginalOutput.OriginalWalk out.reference.graph cut.upper cut.lower w := by
    change OriginalOutput.OriginalWalk out.reference.graph
      (ReferenceDetours.pivotHost out (ReferenceOwnerCoverage.arm out e.left).owner)
      (ReferenceDetours.pivotHost out (ReferenceOwnerCoverage.arm out e.right).owner) w at walk
    rcases directions with ⟨l,r⟩ | ⟨r,l⟩
    · rwa [l,r,exactLeft,exactRight] at walk
    · rw [r,l,exactRight,exactLeft] at walk
      exact HostReference.reverse_walk walk
  have opposite : (cut.upper∈barrier.side ∧ cut.lower∉barrier.side) ∨
      (cut.lower∈barrier.side ∧ cut.upper∉barrier.side) := by
    change (cut.upper∈sideOf part ∧ cut.lower∉sideOf part) ∨ (cut.lower∈sideOf part ∧ cut.upper∉sideOf part)
    simp only [on_side]
    cases l : part.side cut.upper <;> cases r : part.side cut.lower <;> simp_all
  rcases opposite with ⟨first,last⟩ | ⟨last,first⟩
  · exact (barrier.walk_bound between first last).trans short
  · exact (barrier.walk_bound (HostReference.reverse_walk between) last first).trans short

/-- Every retained maximum used as a coarse corridor cut is rejected by
the actual full-row auxiliary cutoff for a factor strictly below one. -/
theorem cut_not_radial (out : Result) (positive : ∀ i,0<(es i).cost) {eta : ℝ≥0} (small : eta<1)
    {cut} (emitted : cut∈ReferenceCorridors.compile out) :
    ¬ReferenceRadialAuxiliary.Eligible out eta (ReferenceDetourIndex.price out positive)
      (ReferenceCorridors.fullId out cut.edge.1) := by
  let id := ReferenceCorridors.fullId out cut.edge.1
  have pays : (out.reference.edges.get id).weight≤(ReferenceDetourIndex.price out positive).get id := by
    have gained := full_cut_detour out positive emitted
    change ((reduced out).get cut.edge.1).weight≤_ at gained
    rwa [HostReferencePairs.reduced_row] at gained
  have hp := out.reference.positive positive id
  have low := mul_lt_mul_of_pos_right small hp
  intro admitted
  exact (not_lt_of_ge (pays.trans admitted)) (by simpa only [one_mul] using low)

end UndirectedSSSP.ReferenceCorridorCutoff
