import NativeOrdinaryDuePublication
import NativeOrdinaryResumedOrigins

/-! A previously accepted tight original letter remains watched through each
actual local callback. Its inward copy is published in the distance cell. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWatchedAdmissions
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

local notation "valid_" => NativeOrdinaryTemporalProgram.ValidCache local_ conn src 0 4 (by decide) q pos span
local notation "execute" => NativeOrdinaryPacketService.execute P r saved i

open NativeOrdinaryDistributedAgenda (entry registered offsets)
local notation "dist" => NativeBranchDispatch.distance P
local notation "idx" => NativeBranchAtomPrograms.index P child
local notation "home" => NativeBranchAtomPrograms.site P child
local notation "handle" => NativeSubatomBusinessRows.handle local_ conn src 0
local notation "inward" => fun (y : Fin n) => handle (LocalCopies.native (idx y) .inward)

local notation "Live" => NativeOrdinaryCallbackRuntime.Live P r saved i
local notation "Box" => NativeOrdinaryCallbackRuntime.Mail P
local notation "task_" => NativeOrdinaryCallbackRuntime.install P r saved i
local notation "valid" => NativeOrdinaryTimelyRuns.Valid P r saved i
local notation "road" => fun j => NativeOrdinaryPacketService.project P r i (NativeSubatomBusinessRows.issued local_ conn src 0 j)

def Watch (y : Fin n) (st : Session) := NativeOrdinaryWatchedPrice.Holds (inward y) (dist y) 0 st.state ∧
  ∀a,st.state.store.machine.reached a≤(dist y:ℝ)

theorem first (j : Nat) (within : j<ticks) (live_ : Live) (box : Box) (letter : NativeOrdinaryMailbox.Deposit P)
    (own : atom P letter.head=child) (tight : letter.price=dist letter.head)
    (funded : (j:ℝ)*(plan).width≤(dist letter.head:ℝ))
    (waiting : NativeOrdinaryPendingDeposits.Waiting P letter box.bank)
    (eligible : NativeOrdinaryResumeExhaustion.Eligible P r saved i j live_.resident)
    (opening : ℝ) (cheap : opening≤(dist letter.head:ℝ))
    (bounded : NativeOrdinaryReceiptBarrier.Bounded P r saved i opening (frame j).slice.lower live_.resident)
    (prior : valid live_.resident)
    (old : ∀e∈live_.resident.state.samples,e.reading.event.key<(j:ℝ)*(plan).width) :
    Watch P r saved i letter.head (((task_).call j live_ box).1.resident) := by
  let y := letter.head
  let target := inward y
  let lo := (frame j).slice.lower
  let xs := NativeOrdinaryMailbox.receive P r i box.bank box.law lo
  let z := NativeOrdinaryPacketService.receipt P r i own letter.walk lo
  obtain ⟨v,listed,same⟩ := NativeOrdinaryPendingDeposits.accepted P letter r i box lo own waiting
  have member : z∈xs := same ▸ listed
  have inSeeds : z.toSeed∈xs.map Receipt.toSeed := List.mem_map.mpr ⟨z,member,rfl⟩
  have floor : lo≤(letter.price:ℝ) := by
    change (NativeOrdinaryExteriorHistory.window P r saved j).1≤(letter.price:ℝ)
    rw [(NativeOrdinaryExteriorHistory.bounds P r saved j within).1,tight]
    exact funded
  have paid (v : Rec) (mem : v∈xs) : lo≤v.floor := by
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp mem
    exact le_rfl
  have price := NativeOrdinaryDueAdmissions.price P r i y own
  have unseen (e : sample) (mem : e∈live_.resident.state.samples) : e.handle≠target := by
    intro named
    have lower := (prior.1.2.actual e mem).2.2.2.1
    rw [named,price] at lower
    exact (old e mem).not_ge (funded.trans lower)
  have capture := NativeOrdinaryInboxCapture.first slot loc opening live_.resident.state
    (xs.map Receipt.toSeed) z.toSeed inSeeds (tight.symm ▸ cheap) floor bounded.1 unseen
  have result := NativeOrdinaryWatchedCalls.run P r saved i j within live_.resident xs opening paid live_.valid eligible bounded
    target letter.price 0 capture
  rw [tight] at result
  unfold Watch
  rw [NativeOrdinaryCallbackRuntime.resumed]
  have after_ := NativeOrdinaryReceiptBarrier.eligible P r saved i j within live_.resident xs opening paid live_.valid eligible bounded
  exact ⟨result,fun a => (after_.1.pending.1 a).le.trans cheap⟩

theorem retain (j : Nat) (within : j<ticks) (live_ : Live) (box : Box) (y : Fin n)
    (watch : Watch P r saved i y live_.resident)
    (eligible : NativeOrdinaryResumeExhaustion.Eligible P r saved i j live_.resident)
    (opening : ℝ) (bounded : NativeOrdinaryReceiptBarrier.Bounded P r saved i opening (frame j).slice.lower live_.resident) :
    Watch P r saved i y (((task_).call j live_ box).1.resident) := by
  let xs := NativeOrdinaryMailbox.receive P r i box.bank box.law (frame j).slice.lower
  have paid (v : Rec) (mem : v∈xs) : (frame j).slice.lower≤v.floor := by
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp mem
    exact le_rfl
  unfold Watch
  rw [NativeOrdinaryCallbackRuntime.resumed]
  have cheap : opening≤(dist y:ℝ) := (bounded.1.pending.1 (inward y)).symm.le.trans (watch.2 _)
  have after_ := NativeOrdinaryReceiptBarrier.eligible P r saved i j within live_.resident xs opening paid live_.valid eligible bounded
  exact ⟨NativeOrdinaryWatchedCalls.resumed P r saved i j within live_.resident xs opening paid live_.valid eligible bounded
    (inward y) (dist y) 0 watch.1,fun a => (after_.1.pending.1 a).le.trans cheap⟩

theorem recorded (j : Nat) (within : j<ticks) (live_ : Live) (box : Box) (y : Fin n)
    (own : atom P y=child) (due : (frame j).slice.Contains (dist y:ℝ))
    (prior : valid live_.resident) (old : ∀e∈live_.resident.state.samples,e.reading.event.key<(j:ℝ)*(plan).width)
    (eligible : NativeOrdinaryResumeExhaustion.Eligible P r saved i j live_.resident)
    (opening : ℝ) (bounded : NativeOrdinaryReceiptBarrier.Bounded P r saved i opening (frame j).slice.lower live_.resident)
    (watch : Watch P r saved i y (((task_).call j live_ box).1.resident)) :
    (y,dist y)∈NativeOrdinaryOriginalReadings.readings P r saved i j live_ box := by
  let xs := NativeOrdinaryMailbox.receive P r i box.bank box.law (frame j).slice.lower
  let out := step_ live_.resident (frame j) (xs.map Receipt.toSeed)
  let target := inward y
  have price := NativeOrdinaryDueAdmissions.price P r i y own
  have localDue : (frame j).slice.Contains (dist (point target):ℝ) := by rw [price];exact due
  have paid (v : Rec) (mem : v∈xs) : (frame j).slice.lower≤v.floor := by
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp mem
    exact le_rfl
  have limit := NativeOrdinaryReceiptBarrier.eligible P r saved i j within live_.resident xs opening paid live_.valid eligible bounded
  have marked := NativeOrdinaryFinishedSamples.step local_ conn src 0 4 (by decide) q pos span live_.resident (frame j)
    (xs.map Receipt.toSeed) live_.valid eligible.1
  have cert := NativeOrdinaryTimelyRuns.step P r saved i j live_.resident xs live_.valid prior
  unfold Watch at watch
  rw [NativeOrdinaryCallbackRuntime.resumed] at watch
  have protected_ : NativeOrdinaryWatchedPrice.Holds target (dist (point target)) 0 out.state := by
    rw [price];exact watch.1
  obtain ⟨e,logged,who,_,direct⟩ := NativeOrdinaryDueCell.found P r saved i opening _ out target
    (NativeOrdinaryDueCell.endpoint P r saved i j target localDue) limit protected_ marked cert
  have suffix_ := (NativeOrdinaryArchiveReceipts.read local_ conn src 0 4 (by decide) q pos span road
    live_.resident (frame j) xs live_.valid live_.sound).1
  change e∈(step_ live_.resident (frame j) (xs.map Receipt.toSeed)).state.samples at logged
  rw [suffix_] at logged
  have fresh := (List.mem_append.mp logged).resolve_right (fun member => by
    have lower := (prior.1.2.actual e member).2.2.2.1
    rw [who,price] at lower
    exact (old e member).not_ge (((NativeBranchPieceScan.contains plan _ _).mp due).1.trans lower))
  unfold NativeOrdinaryOriginalReadings.readings
  rw [NativeOrdinaryCallbackRuntime.resumed]
  apply (NativeOrdinaryOriginalReadings.issued P r saved i _ _ _ _).mpr
  refine ⟨e,fresh,?_,LocalCopies.native (idx y) .inward,who.symm,?_⟩
  · rwa [price] at direct
  · exact NativeInducedParts.site_index P.edges (NativeBranchDispatch.flags P) own

end UndirectedSSSP.NativeOrdinaryWatchedAdmissions
