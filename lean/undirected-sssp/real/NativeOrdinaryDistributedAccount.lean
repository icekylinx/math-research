import NativeOrdinaryDistributedHistory

/-! Apply the recursive meter to the actual saved state and actual
physical work of every live ordinary child, at any prefix of the real
SCC agenda. The same chronological mails account for the inner probes
and the numbered original rows. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDistributedAccount
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryDistributedSweep (Memo)
open NativeOrdinaryDistributedAgenda (entry registered)
open NativeOrdinaryOnlineService (Incoming)
set_option quotPrecheck false
set_option maxHeartbeats 600000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "C" => Fin (r.2.tail.length+1)
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "plan" => NativeBranchPieceScan.compile P r saved
def program (i : C) :=
  let child := NativeBranchDispatch.atom P ((NativeBranchPieceChildren.anchors P r).get i)
  NativeOrdinaryService.compile (NativeBranchLightGraph.input P child) (NativeBranchLightGraph.connected P child)
    (NativeBranchAtomPrograms.start P child) 0 4 (by decide) (NativeOrdinaryPacketService.width P r saved) (plan).positive
    (NativeOrdinaryPacketService.spans P r saved i)

def Receipt (mem : Memo P r saved) : Prop :=
  ∃opening : ℝ, ∃events : List (Nat×List (Incoming P r mem.1)),
    (events.map Prod.fst).Sublist (List.range (NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r))) ∧
    mem.2.resident=NativeOrdinaryPacketService.execute P r saved mem.1 opening events ∧
    (NativeOrdinaryPacketAccount.measured P r saved mem.1 opening events).1=(mem.2.resident.state,mem.2.resident.cache) ∧
    NativeOrdinaryPacketLedger.Paid events.length (NativeOrdinaryPacketAccount.measured P r saved mem.1 opening events).2
    (program P r saved mem.1).depth (program P r saved mem.1).program ∧
    let child := NativeBranchDispatch.atom P ((NativeBranchPieceChildren.anchors P r).get mem.1)
    let extent := 8*(NativeBranchLightGraph.ids P child).length+4*NativeBranchAtomPrograms.vertices P child
    mem.2.resident.counts.rows≤2*extent ∧ mem.2.resident.counts.tests≤extent

theorem of_history (mem : Memo P r saved)
    (witness : NativeOrdinaryDistributedHistory.History P r saved (List.range
      (NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r))) mem) :
    Receipt P r saved mem := by
  obtain ⟨lo,events,ordered,result⟩ := witness
  refine ⟨lo,events,ordered,result,?_,?_,?_⟩
  · rw [result]
    exact NativeOrdinaryPacketAccount.executed P r saved mem.1 lo events
  · exact NativeOrdinaryPacketAccount.charged P r saved mem.1 lo events ordered
  · rw [result]
    exact NativeOrdinaryPacketService.charged P r saved mem.1 lo events

theorem at_prefix (taken rest : List (A×Nat)) (occurred : taken++rest=NativeOrdinaryTicketDispatch.stream P) (k : I)
    (i : Fin ((entry P k).2.tail.length+1)) (mem : Memo P (entry P k) (registered P k))
    (live : NativeColdOrder.Item.hot i mem∈((NativeOrdinaryDistributedHistory.execute P taken).caches.read k).items) :
    Receipt P (entry P k) (registered P k) mem :=
  of_history P (entry P k) (registered P k) mem (NativeOrdinaryDistributedHistory.history P taken rest occurred k i mem live)

theorem final_cache (k : I) (i : Fin ((entry P k).2.tail.length+1)) (mem : Memo P (entry P k) (registered P k))
    (live : NativeColdOrder.Item.hot i mem∈((NativeOrdinaryDistributedAgenda.run P).caches.read k).items) :
    Receipt P (entry P k) (registered P k) mem := by
  apply at_prefix P (NativeOrdinaryTicketDispatch.stream P) [] (List.append_nil _) k i mem
  unfold NativeOrdinaryDistributedAgenda.run at live
  rw [NativeOrdinaryTicketDispatch.fold] at live
  exact live

end UndirectedSSSP.NativeOrdinaryDistributedAccount
