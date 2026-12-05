import NativeOrdinaryOuterLaunch
import NativeOrdinaryTimelyCalls

/-! A selected original site initializes the clipped copy handling it, including zero-price aliases. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryLaunchSeeds
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryService (Receipt Seed)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option maxHeartbeats 1300000
set_option pp.maxSteps 3000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "Child" => Fin (r.2.tail.length+1)
variable (i : Fin (r.2.tail.length+1))
local notation "rep" => (NativeBranchPieceChildren.anchors P r).get i
local notation "child" => atom P rep
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "local_" => input P child
local notation "conn" => connected P child
local notation "src" => start P child
local notation "pts" => NativeSubatomPositiveRoutes.anchors local_ conn src 0
local notation "point" => NativeBranchAtomPrograms.site P child ∘ (pts).site
local notation "G" => OriginalSSSP.Graph P.edges
local notation "q" => NativeOrdinaryPacketService.width P r saved
local notation "pos" => (plan).positive
local notation "span" => NativeOrdinaryPacketService.spans P r saved i
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph local_ conn src 0) (NativeSubatomZeroNames.zero local_ conn src 0)).1
local notation "wires" => NativeSubatomBusinessRows.wires local_ conn src 0
local notation "graph" => OriginalSSSP.Graph local_
local notation "tree" => NativeClippedDiscovery.tree local_ q conn src 0 4 (by decide) pos
local notation "all_" => NativeClippedDiscovery.complete local_ q conn src 0 4 (by decide) pos
local notation "clock" => (tree).erase mark
local notation "slot" => NativeOrdinaryAddresses.slots tree all_
local notation "size" => NativeOrdinaryAddresses.h K
local notation "addr" => NativeOrdinaryAddresses.address tree all_
local notation "source_" => NativeSubatomBusinessRows.handle local_ conn src 0 (LocalCopies.native src .inward)
local notation "root" => fun _ : Fin K => (0:Nat)
local notation "names" => some ∘ (tree).name mark
local notation "ports" => NativeOrdinaryWriters.ports root 0 source_
local notation "loc" => (⟨ports,names,addr⟩ : NativePhysicalCalendar.Addressing (Fin K) (Fin K) clock)
local notation "writer" => NativeOrdinaryWriters.dispatch graph (pts).site wires root 0 source_
local notation "directory" => NativeOrdinaryMeteredJob.prepare graph (pts).site wires root 0 source_
local notation "visitor" => NativeCappedIndexedJob.visitor slot loc writer
local notation "code" => NativeOrdinaryService.compile local_ conn src 0 4 (by decide) q pos span
local notation "Rec" => Receipt G P.source point
local notation "S" => NativeColdPhysical.State (Fin K) (Fin K) clock size
local notation "Session" => NativeOrdinaryService.Session local_ conn src 0 4 (by decide) q pos span
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "begin_" => NativeOrdinaryService.begin local_ conn src 0 4 (by decide) q pos span
local notation "step_" => NativeOrdinaryService.step local_ conn src 0 4 (by decide) q pos span
local notation "ready" => NativeOrdinaryService.Ready local_ conn src 0 4 (by decide) q pos span

local notation "sample" => NativePhysicalCalendar.Sample (Fin K) (Fin K) clock

local notation "shape" => Classical.choice (NativeOrdinaryService.shape local_ conn src 0 4 (by decide) q pos span)
local notation "ticks" => NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r)
local notation "parent" => fun j => NativeClockMachine.Parent.localCell (frame j)
local notation "business" => NativeOrdinaryWriters.writers graph (pts).site wires root
local notation "origin" => (NativeCappedPatchedPaths.origin clock).native


local notation "home" => NativeBranchAtomPrograms.site P child
local notation "dist" => NativeBranchDispatch.distance P
local notation "base" => (fun v => dist (home v))
local notation "price" => (pts).time base
local notation "Q" => NativeOrdinaryTightRead.Records (ambient:=G) (src:=P.source) (point:=point) graph (pts).site wires root dist names
local notation "raw" => NativeOrdinaryHandleExecution.Valid (pts:=pts) base Q
local notation "zone" => NativeColdBuild.full size
local notation "law" => NativeCappedMetricCache.data (price) (code).depth (code).program names
local notation "roads" => fun j => NativeOrdinaryPacketService.project P r i (NativeSubatomBusinessRows.issued local_ conn src 0 j)
local notation "clock_" => (NativeClippedDiscovery.widths local_ q conn src 0 4 (by decide) pos)
local notation "rad" => NativeOrdinaryService.spare local_ conn src 0 4 (by decide) q pos span
local notation "life" => NativeOrdinaryService.reserve local_ conn src 0 4 (by decide) q pos span
local notation "paths" => fun a b => ((NativeOrdinaryBoundaryMetric.build local_ q conn src 0 4 (by decide) pos span).road a b).leg


theorem handle (x : Fin n) (inAtom : atom P x=child) :
    ∃a : Fin K,NativeCappedShape.Own names a ∧ price a≤(dist x:ℝ) := by
  let v := NativeBranchAtomPrograms.index P child x
  let c := LocalCopies.native v .inward
  let a := NativeSubatomBusinessRows.handle local_ conn src 0 c
  have at_ : home c.site=x := NativeInducedParts.site_index P.edges (NativeBranchDispatch.flags P) inAtom
  let road := NativeOrdinaryPacketService.project P r i (NativeSubatomBusinessRows.approach local_ conn src 0 c)
  have path : OriginalOutput.OriginalWalk G P.source (home c.site) (dist x) := by
    rw [at_]
    exact (NativeBranchDispatch.exact P x).1
  have cheap : dist (point a)≤dist x := by
    simpa only [add_zero] using (NativeBranchDispatch.exact P (point a)).2 _ (path.append road.back.walk)
  refine ⟨a,⟨addr a,congrArg some (NativeClippedRowPayments.named tree all_ a)⟩,?_⟩
  rw [NativeOrdinaryTimelyCalls.price_eq]
  exact_mod_cast cheap

theorem seed (x : Fin n) (lo : ℝ) (inAtom : atom P x=child) (early : (dist x:ℝ)≤lo) :
    NativeCappedMetricCache.Seed (price) names lo := by
  obtain ⟨a,located,paid⟩ := handle P r saved i x inAtom
  exact ⟨a,located,paid.trans early⟩

end UndirectedSSSP.NativeOrdinaryLaunchSeeds
