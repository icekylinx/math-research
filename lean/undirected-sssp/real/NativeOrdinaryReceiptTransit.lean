import NativeOrdinaryPendingDeposits
import NativeOrdinaryMailboxTrace

/-! Locate the first actual accepting callback following an exterior emission inside a packet tick, or carry the envelope into the following tick. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryReceiptTransit
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows Packet)
open NativeOrdinaryDistributedSweep (Shared Memo Cache)
open NativeOrdinaryOriginalBook (Book)
open NativeOrdinaryMailbox (Deposit Bank)
open NativeOrdinaryWorldSweep (Acc)
open NativeOrdinaryWorldCalls (Call)
open NativeOrdinaryMailboxTrace (Trace)
open NativeOrdinaryPendingDeposits (Waiting)
open NativeBranchDispatch (atom)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 900000
variable {n m h : Nat} (P : Input n m h)
variable (r : Packet P) (saved : r∈rows P)
local notation "M" => Memo P r saved
local notation "W" => Shared P×Book P
local notation "H" => NativeBranchPieceAccess.height P r.1
local notation "K" => r.2.tail.length
local notation "C" => Call W M K
local notation "owner_" => fun (c : C) => atom P ((NativeBranchPieceChildren.anchors P r).get c.memo.1)
local notation "bank_" => fun (w : W) => w.1.mail.bank
local notation "d" => NativeOrdinaryOutputSweep.driver P r saved
local notation "task" => NativeOrdinaryCallbackRuntime.install P r saved
local notation "tick_" => (NativeOrdinaryOutputSweep.compile P r saved).tick

def calls (j : Nat) (cache : Cache P r saved) (w : W) :=
  NativeOrdinaryWorldCalls.sweep (d j) cache.items (⟨w,cache.opened,[],0,0,0,0⟩ : Acc W M H K)

local notation "pre" => fun (c : C) => bank_ c.before
local notation "post" => fun (j : Nat) (c : C) => bank_ ((d j).visit c.index c.memo c.before).1
local notation "transit" => calls P r saved

theorem chain (j : Nat) (cache : Cache P r saved) (w : W) :
    Trace pre (post j) (bank_ w) (transit j cache w) (bank_ (tick_ j cache w).2) :=
  NativeOrdinaryMailboxTrace.swept (d j) bank_ (fun _ _ _ => rfl) cache.items ⟨w,cache.opened,[],0,0,0,0⟩

variable (letter : Deposit P)
local notation "own" => atom P letter.head
local notation "wait_" => Waiting P letter

theorem delivered {j : Nat} {start stop : Bank P} {cs : List C}
    (trace : Trace pre (post j) start cs stop) (pending : wait_ start) :
    wait_ stop ∨ ∃ls e rs,cs=ls++e::rs ∧ owner_ e=own ∧ wait_ (pre e) ∧ ∀c∈ls,owner_ c≠own := by
  apply NativeOrdinaryMailboxTrace.first trace wait_ (fun c => owner_ c=own) _ pending
  exact fun c waiting different => NativeOrdinaryPendingDeposits.next P letter r saved j c.index c.memo c.before
    (.inl ⟨waiting,different⟩)

theorem emitted (j : Nat) (cache : Cache P r saved) (w : W) (past : List C) (c : C) (rest : List C)
    (events : transit j cache w=past++c::rest)
    (issued : letter∈((task c.memo.1).call j c.memo.2 c.before.1.mail).2.2) :
    wait_ (bank_ (tick_ j cache w).2) ∨
      ∃ls e rs,rest=ls++e::rs ∧ owner_ e=own ∧ wait_ (pre e) ∧ ∀b∈ls,owner_ b≠own := by
  have trace := chain P r saved j cache w
  rw [events] at trace
  have remaining := NativeOrdinaryMailboxTrace.suffix past c rest trace
  exact delivered P r saved letter remaining
    (NativeOrdinaryPendingDeposits.next P letter r saved j c.index c.memo c.before (.inr issued))

end UndirectedSSSP.NativeOrdinaryReceiptTransit
