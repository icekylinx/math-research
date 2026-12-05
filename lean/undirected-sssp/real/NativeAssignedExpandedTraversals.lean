import NativeAssignedExpandedPackets
import NativeAssignedIndexedSeamBills

/-! The weighted internal entries of every physical packet on the actual
expanded sheet use the ordered certificate traversal of its callback
subsequence. Their road prices come from the same numerical occurrence
inventory used for all emitted sheets. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedExpandedTraversals
open scoped NNReal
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

private theorem lesser (a b : H) : road a b≤oldRoad a b := by
  by_cases same : a=b
  · subst b
    rw [NativeAssignedBatchRoads.stationary]
    exact zero_le _
  · have nil : (buckets empty).get b.index=[] := by rw [buckets,BusinessIndex.bucketed_at];rfl
    simp only [adjacent,dite_eq_right same,nil,List.foldl_nil]
    have below (c : ℝ≥0) (o : Option ℝ≥0) : NativeAssignedBatchRoads.charge c o≤c := by
      cases o with
      | none => exact le_rfl
      | some z => exact min_le_left _ _
    rw [NativeAssignedBatchRoads.reference,NativeAssignedBatchRoads.numeric]
    change NativeAssignedBatchRoads.charge (NativeAssignedBatchRoads.charge _ _) _≤(base a b).amount
    exact (below _ _).trans (below _ _)

variable (i : Fin f.roots.size) (k : Packet (NativeLaneAnchors.tree micro ((first).trees i.val)))
local notation "node" => container (frames i.val) k
local notation "oldPage" => label i
local notation "rows" => NativeAssignedPromotedSourceBills.selected out eps C cp δ seed good δ.coe_nonneg large η micro i.val (tick k)
local notation "paid" => NativeMixedFrameBoundaries.packetCost road (frames i.val) (page i) k
local notation "before" => NativeMixedFrameBoundaries.packetCost oldRoad (frames i.val) oldPage k

theorem comparison : paid≤before := by
  rw [NativeAssignedExpandedPackets.price,NativeAssignedPromotedPackets.exact_packet]
  unfold NativeAssignedPromotedPackets.weighted
  apply div_le_div_of_nonneg_right _ (NativeMixedPacketCharges.host_pos k
    (NativeLaneAnchors.positive _ (NativeMemoryRegistration.micro_positive q) ((first).widths i))).le
  apply NNReal.coe_le_coe.mpr
  rw [NativeReserveMetricBounds.zipped,NativeReserveMetricBounds.zipped]
  exact List.sum_le_sum fun z _=>lesser out eps C cp z.1 z.2

theorem traversal : paid≤traverse i k :=
  (comparison out eps C cp δ η i k).trans
    (NativeAssignedPromotedSourceBills.paid_traversal out eps C cp δ seed good δ.coe_nonneg large η micro np empty i k)

theorem bounded (r : Fin (NativeGraftCombinedNames.Count q)) (t : Shape q) (stored : (state).trees.get r=some t)
    (u : Node t) (covers : ∀a∈rows,old q (NativeMemoryCertificateOrigins.origin out eps (copy a))∈u.tree.leaves) :
    paid≤(2*(u.tree.links.map (fun e=>(e.id:ℝ))).sum)/(host k).height :=
  (comparison out eps C cp δ η i k).trans
    (NativeAssignedPromotedSourceBills.bounded out eps C cp δ seed good δ.coe_nonneg large η micro np empty i k r t stored u covers)

theorem actual : ∃r,∃t : Shape q,(state).trees.get r=some t ∧
    paid≤(2*(t.links.map (fun e=>(e.id:ℝ))).sum)/(host k).height := by
  obtain ⟨r,t,stored,paid_⟩:=NativeAssignedPromotedSourceBills.actual out eps C cp δ seed good δ.coe_nonneg large η micro np empty i k
  exact ⟨r,t,stored,(comparison out eps C cp δ η i k).trans paid_⟩

end UndirectedSSSP.NativeAssignedExpandedTraversals
