import NativeOrdinaryVisitTranscripts

noncomputable section
namespace UndirectedSSSP.NativeOrdinaryVisitCharges
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
variable {n m h : Nat} (P : Input n m h)
set_option quotPrecheck false
local notation "I" => Fin (rows P).length
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length

local notation "ticks" => NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P)
local notation "stream" => NativeOrdinaryTicketDispatch.stream P

theorem child (k : I) (i : Fin ((entry P k).2.tail.length+1)) :
    NativeOrdinaryVisitTranscripts.visits P k i [] stream≤
      ticks (NativeBranchPieceCalendars.horizon P (entry P k)) := by
  have bound := NativeOrdinaryVisitTranscripts.projected P k i [] stream
  rwa [NativeOrdinaryDistributedTickets.history,List.length_range] at bound

theorem weighted (k : I) (price : Fin ((entry P k).2.tail.length+1)→Nat) :
    (∑ i, price i * NativeOrdinaryVisitTranscripts.visits P k i [] stream)≤
      (∑ i, price i) * ticks (NativeBranchPieceCalendars.horizon P (entry P k)) := by
  classical
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left (price i) (child P k i))

end UndirectedSSSP.NativeOrdinaryVisitCharges
