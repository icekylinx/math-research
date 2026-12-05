import NativeOrdinaryDueAdmissions
import NativeOrdinaryPricedAdmissions
import NativeOrdinaryBeforeTicket
import NativeOrdinaryDueCell
import NativeOrdinaryPendingDeposits

/-! A tight original letter read in its due callback yields a fresh funded physical
sample, and the output reader publishes that price for its original inward copy. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDuePublication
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

theorem published (j : Nat) (within : j<ticks) (live_ : Live) (box : Box)
    (letter : NativeOrdinaryMailbox.Deposit P) (own : atom P letter.head=child)
    (tight : letter.price=dist letter.head) (due : (frame j).slice.Contains (dist letter.head:ℝ))
    (waiting : NativeOrdinaryPendingDeposits.Waiting P letter box.bank)
    (eligible : NativeOrdinaryResumeExhaustion.Eligible P r saved i j live_.resident)
    (opening : ℝ) (cheap : opening≤(dist letter.head:ℝ))
    (bounded : NativeOrdinaryReceiptBarrier.Bounded P r saved i opening (frame j).slice.lower live_.resident)
    (prior : valid live_.resident)
    (old : ∀e∈live_.resident.state.samples,e.reading.event.key<(j:ℝ)*(plan).width) :
    (letter.head,dist letter.head)∈NativeOrdinaryOriginalReadings.readings P r saved i j live_ box := by
  let y := letter.head
  let target := inward y
  let lo := (frame j).slice.lower
  let xs := NativeOrdinaryMailbox.receive P r i box.bank box.law lo
  let z := NativeOrdinaryPacketService.receipt P r i own letter.walk lo
  have member : z∈xs := by
    obtain ⟨v,mem,eq⟩ := NativeOrdinaryPendingDeposits.accepted P letter r i box lo own waiting
    exact eq ▸ mem
  have price := NativeOrdinaryDueAdmissions.price P r i y own
  have ex : z.price=dist (point z.target) := tight.trans price.symm
  have floor : z.floor≤(z.price:ℝ) := by
    change (NativeOrdinaryExteriorHistory.window P r saved j).1≤(letter.price:ℝ)
    rw [(NativeOrdinaryExteriorHistory.bounds P r saved j within).1,tight]
    exact ((NativeBranchPieceScan.contains plan _ _).mp due).1
  have paid (v : Rec) (mem : v∈xs) : lo≤v.floor := by
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp mem
    exact le_rfl
  have unseen (e : sample) (mem : e∈live_.resident.state.samples) : e.handle≠target := by
    intro named
    have lower := (prior.1.2.actual e mem).2.2.2.1
    rw [named,price] at lower
    exact (old e mem).not_ge (((NativeBranchPieceScan.contains plan _ _).mp due).1.trans lower)
  have exact_ : (frame j).slice.Contains (dist (point z.target):ℝ) := by
    change (frame j).slice.Contains (dist (point target):ℝ)
    rw [price]
    exact due
  have captured := NativeOrdinaryDueCell.delivered P r saved i j within live_.resident xs opening z member ex
    (tight.symm ▸ cheap) floor paid exact_ unseen live_.valid eligible bounded prior
  obtain ⟨ev,seen,who,_,direct⟩ := captured
  have suffix_ := (NativeOrdinaryArchiveReceipts.read local_ conn src 0 4 (by decide) q pos span road
    live_.resident (frame j) xs live_.valid live_.sound).1
  rw [suffix_] at seen
  have fresh := (List.mem_append.mp seen).resolve_right (fun mem => unseen ev mem who)
  unfold NativeOrdinaryOriginalReadings.readings
  rw [NativeOrdinaryCallbackRuntime.resumed]
  apply (NativeOrdinaryOriginalReadings.issued P r saved i _ _ _ _).mpr
  refine ⟨ev,fresh,?_,LocalCopies.native (idx y) .inward,who.symm,?_⟩
  · rw [price] at direct
    exact direct
  · exact NativeInducedParts.site_index P.edges (NativeBranchDispatch.flags P) own

local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "stream" => NativeOrdinaryTicketDispatch.stream P
local notation "prefix_" => NativeOrdinaryPublishedLabels.prefix_ P
variable (k : I)
local notation "p" => entry P k
local notation "ok" => registered P k
local notation "C" => Fin ((p).2.tail.length+1)
local notation "rep_" => fun (c : C) => (NativeBranchPieceChildren.anchors P p).get c
local notation "clock_" => NativeOrdinaryExteriorHistory.frame P p ok
local notation "w_" => (NativeBranchPieceScan.compile P p ok).width
local notation "jOf" => fun (a : A) => a.val-(offsets P).get k
local notation "log_" => NativeOrdinaryPublishedLabels.calls P p ok
local notation "st" => NativeOrdinaryDistributedHistory.execute P

theorem seen (past rest : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::rest=stream)
    (letter : NativeOrdinaryMailbox.Deposit P) (i : C) (own : atom P letter.head=atom P (rep_ i))
    (listed : letter.head∈NativeBranchPieceCalendars.sites P p)
    (tight : letter.price=dist letter.head) (due : (clock_ (jOf a)).slice.Contains (dist letter.head:ℝ))
    (funded : ((st past).shared.banks.read (p).1).store.machine.key letter.head≤(dist letter.head:ℝ))
    (c : NativeOrdinaryWorldCalls.Call (NativeOrdinaryDistributedSweep.Shared P × NativeOrdinaryOriginalBook.Book P)
      (NativeOrdinaryDistributedSweep.Memo P p ok) (p).2.tail.length)
    (called : c∈log_ (jOf a) ((prefix_ past).caches.read k) (prefix_ past).shared) (owner : c.memo.1=i)
    (waiting : NativeOrdinaryPendingDeposits.Waiting P letter c.before.1.mail.bank) :
    NativeOrdinaryPublishedLabels.Seen P letter.head (dist letter.head) := by
  subst i
  obtain ⟨request,low,cheap,bounded⟩ :=
    NativeOrdinaryPricedAdmissions.actual P k past rest a ticket c.memo.1 letter.head own listed due funded c called rfl
  let q_ := prefix_ past
  let now := jOf a
  have available := NativeOrdinaryRetainedInbox.current P past
  have old := NativeOrdinaryResidentCarry.observed P k now (q_.caches.read k) q_.shared (available.2 k) available.1 c called
  have before := NativeOrdinaryBeforeTicket.actual P past rest a k ticket c called
  exact ⟨past,a,k,rest,ticket,c,called,published P p ok c.memo.1 now
    (NativeOrdinaryRetiringCalls.ordinal P past rest a k ticket).2 c.memo.2 c.before.1.mail letter own tight due waiting
    request low cheap bounded old.1 before⟩

end UndirectedSSSP.NativeOrdinaryDuePublication
