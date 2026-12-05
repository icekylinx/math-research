import NativeOrdinaryWatchedCalls
import NativeOrdinaryInboxCapture
import NativeOrdinaryTimelyRuns

/-! A previously unread tight deposit present by the end of its own cell is reported at or before its distance. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDueCell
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
local notation "origin" => (⟨id,id⟩ : NativeClockPhysical.Path clock clock)

local notation "zone" => NativeColdBuild.full size
local notation "memory" => NativeCappedFenceCache.data (code).depth (code).program
local notation "history" => NativeCappedTimelyReceipt.History loc
local notation "above" => NativeCappedFrontierFloor.Above
local notation "physical" => NativeColdPhysical.physical

local notation "dist" => NativeBranchDispatch.distance P

theorem endpoint (j : Nat) (a : Fin K) (contains_ : (frame j).slice.Contains (dist (point a):ℝ)) :
    (dist (point a):ℝ)<(frame j).slice.rightCut.endpoint := by
  have before := ((NativeBranchPieceScan.contains plan _ _).mp contains_).2.1
  have cap := NativeOrdinaryHandlePrices.handle P r saved i a
  change _<(NativeLocalCursor.cell (frame j).active (frame j).nominal (frame j).lo (frame j).hi).rightCut.endpoint
  rw [NativeCappedContacts.upper]
  exact lt_min before (lt_min before cap)

theorem found (opening hi : ℝ) (out : Session) (a : Fin K) (ended : (dist (point a):ℝ)<hi)
    (covers : NativeOrdinaryReceiptBarrier.Bounded P r saved i opening hi out)
    (clock : NativeOrdinaryWatchedPrice.Holds a (dist (point a)) 0 out.state)
    (marked : NativeOrdinaryFinishedSamples.Marked out.state)
    (valid : NativeOrdinaryTimelyRuns.Valid P r saved i out) :
    ∃e∈out.state.samples,e.handle=a ∧ e.reading.event.key≤(dist (point a):ℝ) ∧
      e.before.direct e.handle=some (dist (point a)) := by
  have fired : out.state.store.machine.finished a=true := by
    cases eq : out.state.store.machine.finished a with
    | true => rfl
    | false => exact False.elim (ended.not_ge ((covers.2.1 a eq).trans clock.1))
  obtain ⟨e,listed,who⟩ := List.mem_map.mp (marked a fired)
  obtain ⟨early,seen⟩ := clock.2.2 e listed who (Nat.zero_le _)
  obtain ⟨value,known,cheap⟩ := seen
  have direct : e.before.direct a=some value := known
  have optimal := (NativeBranchDispatch.exact P (point a)).2 _ ((valid.1.2.actual e listed).2.2.2.2.1 a value direct)
  refine ⟨e,listed,who,early,?_⟩
  rw [who,←le_antisymm cheap optimal]
  exact direct

theorem delivered (j : Nat) (within : j<ticks) (st : Session) (xs : List Rec) (opening : ℝ) (z : Rec)
    (received : z∈xs) (exact_ : z.price=dist (point z.target)) (opened : opening≤(z.price:ℝ))
    (floor : z.floor≤(z.price:ℝ)) (paid : ∀v∈xs,(frame j).slice.lower≤v.floor)
    (inCell : (frame j).slice.Contains (dist (point z.target):ℝ)) (unseen : ∀e∈st.state.samples,e.handle≠z.target)
    (well : ready st) (request : NativeOrdinaryResumeExhaustion.Eligible P r saved i j st)
    (before : NativeOrdinaryReceiptBarrier.Bounded P r saved i opening (frame j).slice.lower st)
    (previous : NativeOrdinaryTimelyRuns.Valid P r saved i st) :
    let out := step_ st (frame j) (xs.map Receipt.toSeed)
    ∃e∈out.state.samples,e.handle=z.target ∧ e.reading.event.key≤(dist (point z.target):ℝ) ∧
      e.before.direct e.handle=some (dist (point z.target)) := by
  let zs := xs.map Receipt.toSeed
  have mem : z.toSeed∈zs := List.mem_map.mpr ⟨z,received,rfl⟩
  have tagged := NativeOrdinaryInboxCapture.first slot loc opening st.state zs z.toSeed mem opened floor before.1 unseen
  have after_ := NativeOrdinaryWatchedCalls.run P r saved i j within st xs opening paid well request before
    z.target z.price 0 tagged
  rw [exact_] at after_
  have right_ := NativeOrdinaryReceiptBarrier.eligible P r saved i j within st xs opening paid well request before
  have marked := NativeOrdinaryFinishedSamples.step local_ conn src 0 4 (by decide) q pos span st (frame j) zs well request.1
  have next := NativeOrdinaryTimelyRuns.step P r saved i j st xs well previous
  exact found P r saved i opening _ _ z.target (endpoint P r saved i j z.target inCell) right_ after_ marked next

end UndirectedSSSP.NativeOrdinaryDueCell
