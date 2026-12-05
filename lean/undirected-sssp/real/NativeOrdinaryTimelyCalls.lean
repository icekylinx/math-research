import NativeOrdinaryHandleGeometry
import NativeOrdinaryHandleExecution
import NativeOrdinaryArchiveDeposits
import NativeOrdinaryResumeExhaustion

/-! Equip the installed clipped kernel with the actual ambient potential and its scalar archive. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryTimelyCalls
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
local notation "start_" => start P child
local notation "anchors_" => NativeSubatomPositiveRoutes.anchors local_ conn start_ 0
local notation "siteAt_" => NativeBranchAtomPrograms.site P child ∘ (anchors_).site
local notation "G" => OriginalSSSP.Graph P.edges
local notation "q" => NativeOrdinaryPacketService.width P r saved
local notation "pos" => (plan).positive
local notation "span" => NativeOrdinaryPacketService.spans P r saved i
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph local_ conn start_ 0) (NativeSubatomZeroNames.zero local_ conn start_ 0)).1
local notation "wires" => NativeSubatomBusinessRows.wires local_ conn start_ 0
local notation "graph" => OriginalSSSP.Graph local_
local notation "tree" => NativeClippedDiscovery.tree local_ q conn start_ 0 4 (by decide) pos
local notation "all_" => NativeClippedDiscovery.complete local_ q conn start_ 0 4 (by decide) pos
local notation "clock" => (tree).erase mark
local notation "slot" => NativeOrdinaryAddresses.slots tree all_
local notation "size" => NativeOrdinaryAddresses.h K
local notation "addr" => NativeOrdinaryAddresses.address tree all_
local notation "source_" => NativeSubatomBusinessRows.handle local_ conn start_ 0 (LocalCopies.native start_ .inward)
local notation "root" => fun _ : Fin K => (0:Nat)
local notation "names" => some ∘ (tree).name mark
local notation "ports" => NativeOrdinaryWriters.ports root 0 source_
local notation "loc" => (⟨ports,names,addr⟩ : NativePhysicalCalendar.Addressing (Fin K) (Fin K) clock)
local notation "writer" => NativeOrdinaryWriters.dispatch graph (anchors_).site wires root 0 source_
local notation "directory" => NativeOrdinaryMeteredJob.prepare graph (anchors_).site wires root 0 source_
local notation "visitor" => NativeCappedIndexedJob.visitor slot loc writer
local notation "code" => NativeOrdinaryService.compile local_ conn start_ 0 4 (by decide) q pos span
local notation "Rec" => Receipt G P.source siteAt_
local notation "S" => NativeColdPhysical.State (Fin K) (Fin K) clock size
local notation "Session" => NativeOrdinaryService.Session local_ conn start_ 0 4 (by decide) q pos span
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "begin_" => NativeOrdinaryService.begin local_ conn start_ 0 4 (by decide) q pos span
local notation "step_" => NativeOrdinaryService.step local_ conn start_ 0 4 (by decide) q pos span
local notation "ready" => NativeOrdinaryService.Ready local_ conn start_ 0 4 (by decide) q pos span

local notation "sample" => NativePhysicalCalendar.Sample (Fin K) (Fin K) clock

local notation "shape" => Classical.choice (NativeOrdinaryService.shape local_ conn start_ 0 4 (by decide) q pos span)
local notation "ticks" => NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r)
local notation "parent" => fun j => NativeClockMachine.Parent.localCell (frame j)
local notation "business" => NativeOrdinaryWriters.writers graph (anchors_).site wires root
local notation "origin" => (NativeCappedPatchedPaths.origin clock).native


local notation "home" => NativeBranchAtomPrograms.site P child
local notation "dist" => NativeBranchDispatch.distance P
local notation "base" => (fun v => dist (home v))
local notation "price" => (anchors_).time base
local notation "Q" => NativeOrdinaryTightRead.Records (ambient:=G) (src:=P.source) (point:=siteAt_) graph (anchors_).site wires root dist names
local notation "raw" => NativeOrdinaryHandleExecution.Valid (pts:=anchors_) base Q
local notation "zone" => NativeColdBuild.full size
local notation "law" => NativeCappedMetricCache.data (price) (code).depth (code).program names
local notation "roads" => fun j => NativeOrdinaryPacketService.project P r i (NativeSubatomBusinessRows.issued local_ conn start_ 0 j)
local notation "clock_" => (NativeClippedDiscovery.widths local_ q conn start_ 0 4 (by decide) pos)
local notation "rad" => NativeOrdinaryService.spare local_ conn start_ 0 4 (by decide) q pos span
local notation "life" => NativeOrdinaryService.reserve local_ conn start_ 0 4 (by decide) q pos span
local notation "paths" => fun a b => ((NativeOrdinaryBoundaryMetric.build local_ q conn start_ 0 4 (by decide) pos span).road a b).leg

theorem price_eq (a : Fin K) : price a=(dist (siteAt_ a):ℝ) := by
  simp [NativeClockGaps.Anchors.time,NativeSubatomPositiveRoutes.anchors,Function.comp_def]

theorem fits : NativeCappedProgramRanges.Matches (code).depth (code).program zone := by
  let table := NativeCappedPrepared.packets source_ rad paths life (slot).names clock clock_
  apply NativeCappedProgramRanges.build table life (slot).names clock clock_
  exact (Option.some_get _).symm

theorem kernel (j : Nat) (cache : NativeColdProgram.Saved (code).depth (code).program)
    (s : S) (mask : NativeSplitBlocks.Index size→Prop) (bank : NativeCappedFenceSweep.Bank slot s mask)
    (held : (law cache).Current zone mask) (paid : raw s) :
    let w : NativeColdProgram.Window := ⟨some (q:ℝ),.localCell (frame j)⟩
    NativeOrdinaryHandleExecution.Answer slot base Q (code).depth (code).program names zone mask
      (NativeCappedKernel.run slot (code).leaders (NativeCappedKernel.callback slot loc business)
        (code).depth (code).program w origin cache s) := by
  let w : NativeColdProgram.Window := ⟨some (q:ℝ),.localCell (frame j)⟩
  apply NativeOrdinaryHandleExecution.run slot (code).leaders loc business base Q
    (NativeOrdinaryHandlePrices.clockTransport P r i) _ (code).depth (code).program zone names shape
    (NativeOrdinaryTemporalProgram.layout local_ conn start_ 0 4 (by decide) q pos span)
    (NativeOrdinaryHandleGeometry.licensed local_ conn start_ 0 4 (by decide) q pos span)
    (fits P r saved i) w origin (fun _ => rfl) cache s mask bank held _ paid
  · intro x tag p cuts state flags current cap old
    have actual := NativeOrdinaryScalarArchive.leaf graph (anchors_).site wires root roads 0 source_ dist
      (NativeBranchDispatch.exact P) names addr slot x p cuts state
      (fun a seen => (price_eq P r i a) ▸ cap a seen)
    constructor
    · intro a
      rw [price_eq]
      exact (actual ⟨fun b => (price_eq P r i b) ▸ old.1 b,old.2⟩).1 a
    · exact (actual ⟨fun b => (price_eq P r i b) ▸ old.1 b,old.2⟩).2
  · intro a _
    rw [price_eq]
    exact (NativeOrdinaryHandlePrices.handle P r saved i a).le

end UndirectedSSSP.NativeOrdinaryTimelyCalls
