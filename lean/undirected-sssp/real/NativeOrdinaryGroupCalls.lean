import NativeOrdinaryDistributedCallBounds

/-! Identify a root-group invocation by its packet and local child.
A ticket can account for at most one callback for that child even
when the callback immediately retires. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryGroupCalls
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
variable {n m h : Nat} (P : Input n m h)
set_option quotPrecheck false
local notation "I" => Fin (rows P).length
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length

def log (past : List (A×Nat)) (a : A) (k : I) :=
  let state := NativeOrdinaryDistributedHistory.execute P past
  NativeOrdinaryDistributedCalls.calls P (entry P k) (registered P k)
    (a.val-(offsets P).get k) (state.caches.read k) state.shared

def count (past : List (A×Nat)) (a : A) (k : I) (i : Fin ((entry P k).2.tail.length+1)) :=
  ((log P past a k).map (fun c => if c.memo.1=i then 1 else 0)).sum

theorem once (past : List (A×Nat)) (a : A) (k : I) (i : Fin ((entry P k).2.tail.length+1)) :
    count P past a k i≤1 := NativeOrdinaryDistributedCallBounds.once P past a k i

theorem charged (past rest : List (A×Nat)) (a : A) (k : I)
    (issued : past++(a,k.val)::rest=NativeOrdinaryTicketDispatch.stream P)
    (c) (atCall : c∈log P past a k) :
    NativeOrdinaryDistributedAccount.Receipt P (entry P k) (registered P k)
      (NativeOrdinaryDistributedCalls.checkpoint P (entry P k) (registered P k) (a.val-(offsets P).get k) c) :=
  NativeOrdinaryDistributedCalls.charged P past rest a k issued c atCall

end UndirectedSSSP.NativeOrdinaryGroupCalls
