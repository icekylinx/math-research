import NativeOrdinaryRetirementOrder
import NativeOrdinarySamplePositions

/-! Positioned reading cuts for the very callback observed by the publication agenda. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryArchivedPositions
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryTemporalProgram (Earlier ReverseBound)
open NativeOrdinaryService (Receipt)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 900000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "ticks" => NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r)

variable (i : Fin (r.2.tail.length+1))
local notation "rep" => (NativeBranchPieceChildren.anchors P r).get i
local notation "child" => atom P rep
local notation "local_" => input P child
local notation "conn" => connected P child
local notation "src" => start P child
local notation "q" => NativeOrdinaryPacketService.width P r saved
local notation "pos" => (plan).positive
local notation "light" => NativeOrdinaryPacketService.spans P r saved i
local notation "Rec" => NativeOrdinaryOnlineService.Incoming P r i

theorem executed (opening : ℝ) (events : List (Nat×List Rec)) :
    NativeOrdinarySamplePositions.Placed (NativeOrdinaryPacketService.execute P r saved i opening events).state.samples := by
  let row := fun (v : Nat × List Rec) => (frame v.1,v.2.map Receipt.toSeed)
  let posted := fun v : Nat × List Rec => (frame v.1,v.2)
  let feed := fun v : NativeClockMachine.Frame (q:ℝ) × List Rec => (v.1,v.2.map Receipt.toSeed)
  have frames (xs : List (Nat × List Rec)) : (xs.map posted).map feed=xs.map row := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact congrArg (List.cons (row a)) ih
  change NativeOrdinarySamplePositions.Placed (NativeOrdinaryService.runRows local_ conn src 0 4 (by decide) q pos light opening (plan).cap
    ((events.map posted).map feed)).state.samples
  rw [frames]
  exact NativeOrdinarySamplePositions.run local_ conn src 0 4 (by decide) q pos light opening (plan).cap (events.map row)

local notation "I" => Fin (rows P).length
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "queue" => NativeOrdinaryTicketDispatch.stream P
local notation "prefix_" => NativeOrdinaryPublishedLabels.prefix_ P
local notation "bookrun" => NativeOrdinaryOutputAgenda.Runtime P
local notation "lift" => NativeOrdinaryOutputAgenda.erase P
local notation "written" => NativeOrdinaryOutputAgenda.visit P (NativeOrdinaryOutputAgenda.plans P) (offsets P)
local notation "visit" => NativeOrdinaryDistributedAgenda.visit P (NativeOrdinaryDistributedAgenda.plans P) (offsets P)

local notation "Call_" => fun k : I => NativeOrdinaryWorldCalls.Call
  (NativeOrdinaryDistributedSweep.Shared P × NativeOrdinaryOriginalBook.Book P)
  (NativeOrdinaryDistributedSweep.Memo P (entry P k) (registered P k)) (entry P k).2.tail.length

def PlacedCall (k : I) (j : Nat) (c : Call_ k) : Prop :=
  NativeOrdinarySamplePositions.Placed (((NativeOrdinaryCallbackRuntime.install P (entry P k) (registered P k) c.memo.1).call j c.memo.2 c.before.1.mail).1.resident.state.samples)

theorem actual (taken rest : List (A×Nat)) (a : A) (k : I) (occurred : taken++(a,k.val)::rest=queue) :
    ∀ (c : Call_ k),c∈NativeOrdinaryPublishedLabels.calls P (entry P k) (registered P k)
      (a.val-(offsets P).get k) ((prefix_ taken).caches.read k) (prefix_ taken).shared →
      PlacedCall P k (a.val-(offsets P).get k) c := by
  let packet := entry P k
  let j := a.val-(offsets P).get k
  let st := prefix_ taken
  let times := taken.filterMap (NativeOrdinaryDistributedTickets.read P k)
  let d := NativeOrdinaryOutputSweep.driver P packet (registered P k) j
  let history := NativeOrdinaryDistributedHistory.History P packet (registered P k)
  have old := NativeOrdinaryDistributedHistory.actual P taken k
  rw [←NativeOrdinaryRetirementOrder.prefix P taken] at old
  have fresh := (NativeOrdinaryDistributedHistory.licensed P packet (registered P k) times j).first
  intro c selected
  have stored := NativeOrdinaryWorldCalls.backed d (history times) fresh (st.caches.read k).items
    ⟨st.shared,(st.caches.read k).opened,[],0,0,0,0⟩ old c selected
  let plain : NativeOrdinaryWorldCalls.Call (NativeOrdinaryDistributedSweep.Shared P)
      (NativeOrdinaryDistributedSweep.Memo P packet (registered P k)) packet.2.tail.length := ⟨c.index,c.memo,c.before.1⟩
  obtain ⟨opening,events,chron,same⟩ := NativeOrdinaryDistributedCalls.finished P packet (registered P k) times j plain stored
  change NativeOrdinarySamplePositions.Placed ((NativeOrdinaryDistributedCalls.checkpoint P packet (registered P k) j plain).2.resident.state.samples)
  rw [same]
  exact executed P packet (registered P k) c.memo.1 opening events

end UndirectedSSSP.NativeOrdinaryArchivedPositions
