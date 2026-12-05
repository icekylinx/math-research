import NativeOrdinaryRetainedInbox
import NativeOrdinaryDispatchReceipt
import NativeOrdinaryArchivedPositions

/-! The same returning sample list carries the actual scalar offers, frozen ingress clock and position of every cut. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryArchivedReceipts
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
set_option maxHeartbeats 600000
variable {n m h : Nat} (P : Input n m h) (k : Fin (rows P).length)
local notation "r" => NativeOrdinaryDistributedAgenda.entry P k
local notation "saved" => NativeOrdinaryDistributedAgenda.registered P k
variable (i : Fin ((r).2.tail.length+1))
local notation "child" => atom P ((NativeBranchPieceChildren.anchors P r).get i)
local notation "V" => NativeBranchAtomPrograms.vertices P child
local notation "home" => NativeBranchAtomPrograms.site P child
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "local_" => input P child
local notation "conn" => connected P child
local notation "start_" => start P child
local notation "pts" => NativeSubatomPositiveRoutes.anchors local_ conn start_ 0
local notation "siteAt_" => home ∘ (pts).site
local notation "G" => OriginalSSSP.Graph P.edges
local notation "q" => NativeOrdinaryPacketService.width P r saved
local notation "pos" => (plan).positive
local notation "span" => NativeOrdinaryPacketService.spans P r saved i
local notation "tree" => NativeClippedDiscovery.tree local_ q conn start_ 0 4 (by decide) pos
local notation "clock" => (tree).erase mark
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph local_ conn start_ 0) (NativeSubatomZeroNames.zero local_ conn start_ 0)).1
local notation "sample" => NativePhysicalCalendar.Sample (Fin K) (Fin K) clock
local notation "handle" => NativeSubatomBusinessRows.handle local_ conn start_ 0
local notation "roads" => fun j => NativeOrdinaryPacketService.project P r i (NativeSubatomBusinessRows.issued local_ conn start_ 0 j)


local notation "session" => NativeOrdinaryService.Session local_ conn start_ 0 4 (by decide) q pos span
local notation "live" => NativeOrdinaryCallbackRuntime.Live P r saved i

local notation "I" => Fin (rows P).length
local notation "queue" => NativeOrdinaryTicketDispatch.stream P

local notation "wires" => NativeSubatomBusinessRows.wires local_ conn start_ 0
local notation "graph" => OriginalSSSP.Graph local_
local notation "root" => fun _ : Fin K => (0:Nat)
local notation "source_" => handle (LocalCopies.native start_ .inward)
local notation "all_" => NativeClippedDiscovery.complete local_ q conn start_ 0 4 (by decide) pos
local notation "address" => NativeOrdinaryAddresses.address tree all_
local notation "names" => some ∘ (tree).name mark
local notation "ports" => NativeOrdinaryWriters.ports root 0 source_
local notation "loc" => (⟨ports,names,address⟩ : NativePhysicalCalendar.Addressing (Fin K) (Fin K) clock)
local notation "business" => NativeOrdinaryWriters.writers graph (pts).site wires root
local notation "dist" => NativeBranchDispatch.distance P
local notation "Book" => NativeOrdinaryRetiredArchive.Archive P k i
local notation "records" => NativeOrdinaryTightRead.Records (ambient:=G) (src:=P.source) (point:=siteAt_) graph (pts).site wires root dist names

def opening (book : Book) : ℝ := book.resident.state.store.machine.reached source_
structure Certified (book : Book) : Prop where
  writes : records book.resident.state.store.machine.body book.resident.state.samples
  scalar : NativeCappedTimelyReceipt.History loc (opening P k i book) (NativeColdPhysical.physical book.resident.state)
  literal : NativeActivePropagation.LiteralOffers business loc (NativeColdPhysical.physical book.resident.state)
  placed : NativeOrdinarySamplePositions.Placed book.resident.state.samples

theorem certified (book : Book) : Certified P k i book := by
  have raw := (NativeOrdinaryRetainedInbox.archive P k i book).1.2
  obtain ⟨past,a,rest,whole,c,called,idx,same⟩ := book.observed
  subst i
  obtain ⟨lo,after_⟩ := NativeOrdinaryDispatchReceipt.actualCall P past rest a k whole c called
  have positions := NativeOrdinaryArchivedPositions.actual P past rest a k whole c called
  have eq := eq_of_heq same
  rw [eq] at after_ positions
  have anchor : opening P k c.memo.1 book=lo := after_.1.pending.1 _
  exact ⟨raw,anchor.symm ▸ after_.1,after_.2.2.1,positions⟩

end UndirectedSSSP.NativeOrdinaryArchivedReceipts
