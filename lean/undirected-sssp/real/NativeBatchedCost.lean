import NativeBufferedForest

/-! Bound the total cardinality of all actual parent-local DFS input
vectors. Distinct group/child ordinals read distinct descriptor slots,
so an occurrence is scanned in at most one parent adjacency row. -/

noncomputable section
set_option maxHeartbeats 1050000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeBatchedCost
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupProjection (address)
open NativeRosterDirectory (Compiled Parent)
open NativeBatchedFinish (Tables)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "old" => NativeShadowMerge.records q limit
variable (idx : Compiled (NativeShadowMerge.records q limit)) (data : NativeStoredShadow.Shared q limit)
  (table : Tables q limit idx data)

def source (a : (p : Parent old) × Fin (idx.data.get p).size) := address old ((idx.kids a.1).get a.2)

theorem injective : Function.Injective (source q limit idx) := by
  intro a b same
  have left := idx.read a.1 a.2
  have right := idx.read b.1 b.2
  change idx.back.get (source q limit idx a)=some a at left
  change idx.back.get (source q limit idx b)=some b at right
  exact Option.some.inj (left.symm.trans ((congrArg idx.back.get same).trans right))

private theorem complete :
    (NativePhysicalPreorder.run (NativeIntegerRouting.state old)).sites.Perm (List.finRange _) :=
  NativePhysicalPreorder.partition _ (NativeIntegerRouting.good old) (NativeRecordLegs.edges q limit)

theorem outgoing :
    (∑p,∑i,((NativeBatchedFinish.outgoing q limit idx data table p).get i).length)≤data.arcs.length := by
  classical
  let charge (p : Parent old) (i : Fin (idx.data.get p).size) :=
    ((NativeBatchedFinish.outgoing q limit idx data table p).get i).length
  let stored (p : Parent old) := (table.edges.get p).length
  have portion : (∑z : (p : Parent old) × Fin (idx.data.get p).size,charge z.1 z.2)≤∑p,stored p := by
    apply Finset.sum_le_sum_of_injOn (source q limit idx) (injective q limit idx).injOn (Finset.subset_univ _)
    · exact fun z _ => NativeBatchedFinish.row_bound q limit idx data table z.1 z.2
    · exact fun _ _ _ => Nat.zero_le _
  rw [Fintype.sum_sigma' charge] at portion
  have all : (∑p,stored p)=data.arcs.length := by
    unfold stored
    rw [table.retained]
    apply NativeSharedPlanning.route_volume
    exact complete q limit
  exact portion.trans_eq all

theorem seeds : (∑p,(NativeBatchedFinish.roots q limit idx data table p).length)≤(NativeCatalogBoundaries.catalog old).entries.length := by
  have eligible (p) := List.length_filterMap_le (NativeRootDispatch.localize (fun p => (idx.data.get p).size) p) (table.roots.get p)
  have upper := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => eligible p)
  change (∑p,(NativeBatchedFinish.roots q limit idx data table p).length)≤∑p,(table.roots.get p).length at upper
  have counts : (∑p,(table.roots.get p).length)=∑p,(idx.data.get p).size := by
    rw [table.starts]
    apply NativeRootDispatch.volume
    exact complete q limit
  exact upper.trans_eq (counts.trans idx.cells)

end UndirectedSSSP.NativeBatchedCost
