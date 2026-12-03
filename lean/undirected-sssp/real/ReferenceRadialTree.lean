import ReferenceRadialReplay
import ReferenceArmMinimax

/-! Every retained owner edge has a fundamental cut after the pivots
are identified. A radial row crossing such a cut pays either for crossing
the original cut itself or for crossing it on its paid pivot detour. -/

noncomputable section

namespace UndirectedSSSP.ReferenceRadialTree

open scoped NNReal
open OriginalOutput (Edge)
open ReferenceDetours (Host)
open ReferenceRadialAuxiliary (ReducedId compile project projectRow)
open ReferenceRadialReplay (owner Paid)
open ReferenceOwnerSeparation (Fundamental)
open MSTTreeBuilder (Named Good)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included
private abbrev reduced (out : Result) := HostReferencePairs.reduce out.reference.edges
private abbrev tagged (out : Result) := ReferenceMarkedForest.graph (reduced out)
private abbrev selected (out : Result) := ReferenceMarkedForest.unionIds out.first out.connected

private theorem named_selected {n m : Nat} {W : Type*} {g : TruncatedPrim.Graph n m W}
    {ids : List (Fin m)} {tree : Named n m} (good : Good g ids tree) : tree.ids ⊆ ids := by
  induction good with
  | vertex => simp [Named.ids]
  | join _ _ d retained _ _ _ left right =>
    intro i found
    rcases List.mem_cons.mp found with rfl | inside
    · exact retained
    · rcases List.mem_append.mp inside with l | r
      · exact left l
      · exact right r

private theorem uncut_selected (out : Result) : ReferenceOwners.uncut out ⊆ selected out :=
  fun i present => named_selected out.tree.valid ((ReferenceOwners.uncut_iff out i).mp present).1

private def hostSide (out : Result) (side : Host out → Bool) (x : Host out) : Bool :=
  decide (side x ≠ side (owner out x))

private def projectedSide (out : Result) (side : Host out → Bool) :
    Fin (out.reference.index.size + 1) → Bool :=
  Fin.cases false (hostSide out side)

private theorem projectedSide_at (out : Result) (side : Host out → Bool) (x : Host out) :
    projectedSide out side (project out x) = hostSide out side x := by
  by_cases pivot : ReferenceCorridors.pivotBits out x = true
  · have recovered := ReferenceRadialReplay.at_pivot out x pivot
    simp [project,pivot,projectedSide,hostSide,recovered]
  · simp [project,pivot,projectedSide]

private theorem fullPrice_le {out : Result} {i : ReducedId out}
    (part : Fundamental (tagged out) (selected out) i)
    {x y : Host out} {cost : ℝ≥0} (paid : Paid out x y cost)
    (cross : hostSide out part.side x ≠ hostSide out part.side y) :
    ((reduced out).get i).weight ≤ cost := by
  by_contra! cheap
  obtain ⟨s,d,physical,detour,price⟩ := paid
  have sShort : s < ((reduced out).get i).weight :=
    (lt_of_le_of_lt ((le_add_right le_rfl).trans price) cheap)
  have dShort : d < ((reduced out).get i).weight :=
    (lt_of_le_of_lt ((le_add_left le_rfl).trans price) cheap)
  have sites := ReferenceArmMinimax.full_walk_cheap part physical sShort
  have pivots := ReferenceArmMinimax.full_walk_cheap part detour dShort
  exact cross (by simp only [hostSide,sites,pivots])

/-- A cut for an actual retained owner edge in the radial auxiliary graph.
It isolates a side away from the identified pivot and certifies both unique
tree crossing and the original edge price as a lower cut bound. -/
structure RadialCut (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (i : ReducedId out) where
  side : Fin (out.reference.index.size+1) → Bool
  root : side 0 = false
  separates : side (project out ((reduced out).get i).left) ≠ side (project out ((reduced out).get i).right)
  only : ∀ j∈ReferenceOwners.uncut out,
    side (project out ((reduced out).get j).left) ≠ side (project out ((reduced out).get j).right) → j=i
  minPrice : ∀ j : Fin (compile out eta positive).size,
    side ((compile out eta positive).get j).left ≠ side ((compile out eta positive).get j).right →
    ((reduced out).get i).weight ≤ ((compile out eta positive).get j).weight

/-- A cheap paid pivot detour cannot bypass a heavier retained owner edge.
The cut is on the fully compiled radial graph, including parallel collapse. -/
theorem fundamental (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    {i : ReducedId out} (retained : i ∈ ReferenceOwners.uncut out) :
    Nonempty (RadialCut out eta positive i) := by
  obtain ⟨part⟩ := ReferenceOwnerSeparation.fundamental (tagged out) (selected out)
    (fun j h => (ReferenceMarkedForest.union_fixed out.first out.connected j).mp h)
    (uncut_selected out retained)
  refine ⟨⟨projectedSide out part.side,rfl,?_,?_,?_⟩⟩
  · rw [projectedSide_at,projectedSide_at,hostSide,hostSide,
      ReferenceRadialReplay.arm_same_owner out i retained]
    have separates := part.separates
    change part.side ((reduced out).get i).left ≠ part.side ((reduced out).get i).right at separates
    cases left : part.side ((reduced out).get i).left <;>
      cases right : part.side ((reduced out).get i).right <;>
      cases center : part.side (owner out ((reduced out).get i).right) <;>
      simp_all
  · intro j kept crosses
    rw [projectedSide_at,projectedSide_at,hostSide,hostSide,
      ReferenceRadialReplay.arm_same_owner out j kept] at crosses
    apply part.only j (uncut_selected out kept)
    intro same
    change part.side ((reduced out).get j).left = part.side ((reduced out).get j).right at same
    exact crosses (by rw [same])
  · intro j crosses
    obtain ⟨row,actual,paid⟩ := ReferenceRadialReplay.edge_paid out eta positive j
    rw [actual] at crosses ⊢
    change projectedSide out part.side (project out row.left) ≠
      projectedSide out part.side (project out row.right) at crosses
    rw [projectedSide_at,projectedSide_at] at crosses
    exact fullPrice_le part paid crosses

end UndirectedSSSP.ReferenceRadialTree
