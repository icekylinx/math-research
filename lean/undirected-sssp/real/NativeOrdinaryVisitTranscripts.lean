import NativeOrdinaryGroupCalls
import NativeOrdinaryDistributedTickets

noncomputable section
namespace UndirectedSSSP.NativeOrdinaryVisitTranscripts
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
variable {n m h : Nat} (P : Input n m h)
set_option quotPrecheck false
local notation "I" => Fin (rows P).length
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length

def visits (k : I) (i : Fin ((entry P k).2.tail.length+1)) (past : List (A×Nat)) :
    List (A×Nat)→Nat
  | [] => 0
  | z::zs => (if z.2=k.val then NativeOrdinaryGroupCalls.count P past z.1 k i else 0) +
      visits k i (past++[z]) zs

theorem projected (k : I) (i : Fin ((entry P k).2.tail.length+1))
    (past xs : List (A×Nat)) :
    visits P k i past xs≤(xs.filterMap (NativeOrdinaryDistributedTickets.read P k)).length := by
  induction xs generalizing past with
  | nil => simp [visits]
  | cons z xs ih =>
    have tail := ih (past++[z])
    by_cases same : z.2=k.val
    · have one := NativeOrdinaryGroupCalls.once P past z.1 k i
      simp only [visits,same,ite_true,List.filterMap_cons,NativeOrdinaryDistributedTickets.read,
        List.length_cons] at *
      omega
    · simp only [visits,same,ite_false,Nat.zero_add,List.filterMap_cons,
        NativeOrdinaryDistributedTickets.read] at *
      exact tail

end UndirectedSSSP.NativeOrdinaryVisitTranscripts
