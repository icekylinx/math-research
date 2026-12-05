import NativeAssignedExpandedTraversals
import NativeAssignedOwnedProgram

/-! Separate the actual batch-priced completed bill into seams of the expanded sheet and its original positive owners. Each owner pays the source-tree traversal of at most two physical packet occurrences. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedExpandedOwnerBills
open scoped NNReal BigOperators
open NativeAdjacentBoundaries (edges)
open NativeAssignedAnchorShortcuts (dated)
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open AffordablePlacement (Container)
open MarkTree (Site)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
  (δ : ℝ≥0) (η : ℝ)
local notation "D" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "seed" => (0 : Fin (capacity q D))
local notation "Y" => NativeAssignedPromotedJobs.family q P D δ seed good δ.coe_nonneg large η micro np
local notation "label" => NativeFiberJobs.handle Y T
local notation "page" => NativeAssignedInertAnchors.expanded q P D δ seed good δ.coe_nonneg large η micro np
local notation "H" => Handle q D
local notation "pool" => List.finRange f.roots.size
local notation "treeAt" => (Y).trees


open NativeSoftBodyPacketSites (Packet container tick)
open NativePhysicalReserveTable (embed subtree)
open NativeReserveMetricBounds (names span)
open NativeGraftPacketHosts (host)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeCertificateRestrictions (Node)
open NativeGraftInnerSources (Shape old)
local notation "first" => NativeAssignedRegularExecution.family q P D δ seed good δ.coe_nonneg large (fun _=>0) (fun _=>0)
local notation "frames" => NativeAssignedPromotedJobs.frames q P D δ seed good δ.coe_nonneg large η micro
local notation "road" => fun a b=>(NativeAssignedBatchRoads.reference out eps C cp a b).amount
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "pts" => NativeCappedMemory.anchors q P D
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "empty" => ([] : List (Offer G pts))
local notation "oldRoad" => fun a b=>(adjacent base (buckets empty) a b).amount
local notation "traverse" => NativeAssignedPromotedSourceBills.traversal out eps C cp δ seed good δ.coe_nonneg large η micro
local notation "state" => NativeGraftCombinedRoster.state (NativeGraftPhysicalRouter.canonical q limit ε)
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "copy" => NativePreplacementRoster.copy q (out.forest eps) clocks fit (D).shapes (D).positive

open NativeMixedFrameBoundaries (packetCost packets bridges)
open NativeGraftPacketHosts (host)
local notation "targets" => NativeAssignedPromotedOwners.Owns q P D δ seed good δ.coe_nonneg large η
variable (i : Fin f.roots.size)
local notation "lanes" => NativeLaneAnchors.tree micro ((first).trees i.val)
local notation "group" => NativeAssignedPromotedPacketAccounts.entries out eps C cp δ η i
local notation "active" => NativeAssignedOwnedProgram.owners ((D).trees i.val)
local notation "due" => packetCost road (frames i.val) (page i)
local notation "prior" => packetCost oldRoad (frames i.val) (label i)
local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "roots" => NativeCatalogBoundaries.trees (NativeShadowMerge.records q limit)
local notation "treeOf" => NativeGraftCombinedForest.tree bank
local notation "selected" => NativeAssignedPromotedSourceBills.selected out eps C cp δ seed good δ.coe_nonneg large η micro

def roads := bridges road (frames i.val) (page i)
def packetsAt := ((packets lanes).map due).sum

theorem split (xs : List (Fin f.roots.size)) :
    (xs.map (fun j => NativeAdjacentAllowance.bill road ((Y).trees j.val) (page j))).sum=
    (xs.map (roads out eps C cp δ η)).sum+(xs.map (packetsAt out eps C cp δ η)).sum := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    have root := NativeMixedFrameBoundaries.split road (frames j.val) (page j)
    change NativeAdjacentAllowance.bill road ((Y).trees j.val) (page j)=
      roads out eps C cp δ η j+packetsAt out eps C cp δ η j at root
    simp only [List.map_cons,List.sum_cons,root,ih]
    ring

theorem actual : (NativeAssignedIndexedAnchorRoads.total out eps C cp δ η:ℝ)=
    ((pool).map (roads out eps C cp δ η)).sum+((pool).map (packetsAt out eps C cp δ η)).sum := by
  rw [NativeAssignedIndexedExteriorDebits.real_cost,←split out eps C cp δ η pool]
  let pack := fun (j : Fin f.roots.size) => edges ((Y).trees j.val) (page j)
  let price := fun z : ℝ×H×H => (road z.2.1 z.2.2:ℝ)/z.1
  have add (xs : List (Fin f.roots.size)) : ((xs.flatMap pack).map price).sum=
      (xs.map (fun j=>( (pack j).map price).sum)).sum := by
    induction xs with
    | nil => rfl
    | cons j xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
  exact add pool

theorem entries (c : Container ((D).trees i.val)) (positive : 0<c.height) :
    (group c).length≤2 ∧
    (((group c).map due).sum≤0 ∨ ∃t∈roots,∃h∈NativePreplacementClocks.hosts C cp (treeOf t),
      h.level.now.tape.unit=c.height ∧
      (∀k∈group c,∀a∈selected i.val (tick k),old q (NativeMemoryCertificateOrigins.origin out eps (copy a))∈h.source.tree.leaves) ∧
      ((group c).map due).sum≤4*NativePreplacementClocks.ratio h) := by
  refine ⟨NativeAssignedPromotedPacketAccounts.multiplicity out eps C cp δ η i c,?_⟩
  have cheap : ((group c).map due).sum≤((group c).map prior).sum :=
    List.sum_le_sum fun k _=>NativeAssignedExpandedTraversals.comparison out eps C cp δ η i k
  rcases NativeAssignedPromotedPacketAccounts.issued out eps C cp δ η i c empty positive with zero|⟨t,kept,h,on,fee,all,paid⟩
  · exact .inl (cheap.trans_eq zero)
  · exact .inr ⟨t,kept,h,on,fee,all,cheap.trans paid⟩

theorem nonnegative (k : Packet lanes) : 0≤due k := by
  rw [NativeAssignedExpandedPackets.price]
  unfold NativeAssignedPromotedPackets.weighted
  exact div_nonneg (NNReal.coe_nonneg _) (NativeMixedPacketCharges.host_pos k
    (NativeLaneAnchors.positive _ np ((first).widths i))).le

theorem owners : packetsAt out eps C cp δ η i=∑c∈active,((group c).map due).sum := by
  apply NativeAssignedOwnedProgram.partitionWith out eps C cp δ η i empty
  intro k free
  exact le_antisymm ((NativeAssignedExpandedTraversals.comparison out eps C cp δ η i k).trans_eq free)
    (nonnegative out eps C cp δ η i k)

end UndirectedSSSP.NativeAssignedExpandedOwnerBills
