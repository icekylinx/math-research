import NativeMixedFrameBoundaries

/-! Replace every internal packet term in the measured all-depth failure
bound by a traversal of its actual selected original-source stream, divided
by that packet's physical unit. The connecting joins remain separate.
No bound on the sum of traversals is assumed. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeMixedSourceBills
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeSoftBodyPacketSites (Packet container tick)
open NativeMixedFrameBoundaries (packets packetCost packetBill bridgeBill)
open NativeGraftPacketHosts (host)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryRegistration (micro)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativePhysicalReserveTable (subtree embed)
open NativeReserveMetricBounds (span)
open NativeAdjacentBoundaries (edges)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0}
  {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)} {d : Directory _ f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "base" => NativeMemoryPhysicalRoutes.quotes q P D
variable (δ η : ℝ) (slot : Fin (NativeMemoryJobs.capacity q (out.forest eps))) (offers : List (Offer
  (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps))))
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "frame" => NativeMemoryJobs.frames q P D δ η (micro q)
local notation "old" => NativeMemoryJobs.oldTrees q P D δ
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "X" => NativeMemoryJobs.family q P D δ η (micro q) np
local notation "label" => NativeFiberJobs.handle X T
local notation "fare" => fun x y => (adjacent base (buckets offers) x y).amount
local notation "js" => (NativeMemoryRegistration.raw q P D δ η slot).jobs

def traversal (i : Fin f.roots.size) (p : Packet (NativeLaneAnchors.tree (micro q) ((old) i.val))) : ℝ :=
  NativeMemoryInstalledRoutes.bill out eps (NativeRetimeComponentGeometry.packetRows out eps δ η (micro q) i.val (tick p)) /
    (host p).height

theorem packet (i : Fin f.roots.size) (p : Packet (NativeLaneAnchors.tree (micro q) ((old) i.val))) :
    packetCost fare (frame i.val) (label i) p≤traversal out eps δ η i p := by
  let c := container (frame i.val) p
  let atLeaf := (label i) ∘ embed c
  have positive := NativeMixedPacketCharges.host_pos p (NativeLaneAnchors.positive _ np
    ((NativeMemoryJobs.first q P D δ i.val).positive ((D).positive i)))
  apply (NativeAdjacentBoundaries.uniform fare (subtree c) atLeaf (host p).height positive
    (fun e mem => (NativePacketUnitBills.actual q P D δ η (micro q) np i p e mem).ge)).trans
  apply div_le_div_of_nonneg_right _ positive.le
  rw [show NativeReserveMetricBounds.names (subtree c) atLeaf=_ from NativeMemoryPacketBills.actual out eps δ η (micro q) np i p]
  rw [NativeReserveMetricBounds.zipped,NNReal.coe_list_sum]
  unfold NativeMemoryInstalledRoutes.bill
  simp only [List.map_map,Function.comp_def]
  apply List.sum_le_sum
  intro e _
  rw [NativeMemoryPhysicalRoutes.priced]
  exact_mod_cast NativeRetimeMixedService.cheaper base (buckets offers) e.1 e.2

def root (i : Fin f.roots.size) : ℝ := ((packets _).map (traversal out eps δ η i)).sum

theorem atRoot (i : Fin f.roots.size) : packetBill q P D δ η offers i≤root out eps δ η i :=
  List.sum_le_sum (fun p _ => packet out eps δ η offers i p)

theorem charged (compare : DecidableLE ℝ) :
    (NativeMixedForestBudget.failed q P D δ η slot offers compare:ℝ)≤
      70*((js).map (fun j => (OrderedCuts.rank.lpack j.original.tree:ℝ))).sum+
        48*(((js).map (fun j => bridgeBill q P D δ η offers j.root)).sum+
          ((js).map (fun j => root out eps δ η j.root)).sum) := by
  apply (NativeMixedFrameBoundaries.charged q P D δ η slot offers compare).trans
  gcongr
  exact List.sum_le_sum (fun j _ => atRoot out eps δ η offers j.root)

end UndirectedSSSP.NativeMixedSourceBills
