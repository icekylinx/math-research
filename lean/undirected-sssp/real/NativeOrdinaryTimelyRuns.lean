import NativeOrdinaryTimelyCalls
import NativeCappedRoots

/-! A resident retains the same split bank and metric cache across every delivered exterior cell. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryTimelyRuns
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


def Valid (st : Session) := raw st.state ∧ ∃mask : NativeSplitBlocks.Index size→Prop,
  NativeCappedFenceSweep.Bank slot st.state mask ∧ ∀mem,st.cache=some mem→(law mem).Current zone mask

theorem initial (lo : ℝ) (seed : NativeCappedMetricCache.Seed (price) names lo) :
    Valid P r saved i (begin_ lo (plan).cap) := by
  constructor
  · constructor
    · intro a
      rw [NativeOrdinaryTimelyCalls.price_eq]
      exact (NativeOrdinaryHandlePrices.opening P r saved i lo a).le
    · constructor
      · intro a d miss
        cases miss
      · constructor <;> intro rec impossible <;> cases impossible
      · intro e impossible
        cases impossible
      · exact .nil
  · refine ⟨fun _ => False,(NativeColdPhysical.first slot _).2,?_⟩
    intro mem present
    obtain rfl := Option.some.inj present
    exact NativeCappedMetricCache.first (price) (code).depth (code).program names zone lo seed
      (NativeOrdinaryTimelyCalls.fits P r saved i) (NativeCappedRoots.whole _)

private theorem unchanged (xs : List (Seed K)) (s : S) (mask : NativeSplitBlocks.Index size→Prop)
    (old : NativeCappedFenceSweep.Bank slot s mask) :
    NativeCappedFenceSweep.Bank slot (xs.foldl (NativeOrdinaryService.offer slot) s) mask := by
  induction xs generalizing s with
  | nil => exact old
  | cons z xs ih =>
    apply ih (NativeOrdinaryService.offer slot s z)
    exact NativeColdOffers.current slot _ _ old.1 old.2

theorem step (j : Nat) (st : Session) (ds : List Rec) (ok : ready st) (history : Valid P r saved i st) :
    Valid P r saved i (step_ st (frame j) (ds.map Receipt.toSeed)) := by
  obtain ⟨old,mask,bank,held⟩ := history
  let xs := ds.map Receipt.toSeed
  let live := xs.foldl (NativeOrdinaryService.offer slot) st.state
  have stored := unchanged P r saved i xs st.state mask bank
  have keys := NativeOrdinaryHandlePrices.deposits P r saved i st.state ds (fun a => (NativeOrdinaryTimelyCalls.price_eq P r i a) ▸ old.1 a)
  have funded := NativeOrdinaryArchiveDeposits.funded graph (anchors_).site wires root dist names slot st.state ds old.2
  have priced : raw live := ⟨fun a => (NativeOrdinaryTimelyCalls.price_eq P r i a).symm ▸ keys a,funded⟩
  have same := NativeOrdinaryFinishedSamples.fed slot st.state xs
  have balance := ok.2
  rw [←same.1] at balance
  unfold NativeOrdinaryService.step NativeOrdinaryService.advance
  split
  · exact ⟨priced,mask,stored,fun _ absent => by cases absent⟩
  next cache found =>
    let w : NativeColdProgram.Window := ⟨some (q:ℝ),.localCell (frame j)⟩
    let job := NativeOrdinaryMeteredJob.action graph (anchors_).site wires root 0 source_ names addr slot directory
      (code).leaders (code).program w cache live
    have actual : (job.eval st.counts).1=NativeCappedKernel.run slot (code).leaders
        (NativeCappedKernel.callback slot loc business) (code).depth (code).program w origin cache live := by
      rw [(job.correct st.counts balance trivial).1,NativeCappedKernel.physical]
    have next := NativeOrdinaryTimelyCalls.kernel P r saved i j cache live mask stored (held cache found) priced
    rw [←actual] at next
    obtain ⟨paid,new_,valid,_,current⟩ := next
    exact ⟨paid,new_,valid,current⟩

theorem executed (lo : ℝ) (seed : NativeCappedMetricCache.Seed (price) names lo) (xs : List (Nat×List Rec)) :
    Valid P r saved i (NativeOrdinaryPacketService.execute P r saved i lo xs) := by
  let run := fun (s : Session) (x : Nat×List Rec) => step_ s (frame x.1) (x.2.map Receipt.toSeed)
  have all_ (rows_ : List (Nat×List Rec)) (st : Session) (ok : ready st) (v : Valid P r saved i st) :
      Valid P r saved i (rows_.foldl run st) := by
    induction rows_ generalizing st with
    | nil => exact v
    | cons row_ rows_ ih =>
      exact ih _ (NativeOrdinaryService.step_valid local_ conn start_ 0 4 (by decide) q pos span st _ _ ok)
        (step P r saved i row_.1 st row_.2 ok v)
  have good := all_ xs (begin_ lo (plan).cap) (NativeOrdinaryCallbackRuntime.opening P r saved i lo).valid
    (initial P r saved i lo seed)
  simpa only [NativeOrdinaryPacketService.execute,NativeOrdinaryService.run,NativeOrdinaryService.runRows,
    NativeOrdinaryService.eraseReceipts,List.foldl_map,run] using good

end UndirectedSSSP.NativeOrdinaryTimelyRuns
