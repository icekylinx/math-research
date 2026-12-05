import NativeOrdinaryWorldCalls
import NativeOrdinaryDistributedAccount

/-! Recover the recursive account of each child actually called during a
packet ticket, including its final callback when the returned cursor is
empty. Mail is read from the intermediate world of this very invocation. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDistributedCalls
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryDistributedSweep (Shared Memo Cache driver)
open NativeOrdinaryDistributedHistory (History execute)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
open NativeOrdinaryWorldCalls (Call)
set_option quotPrecheck false
set_option maxHeartbeats 600000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "H" => NativeBranchPieceAccess.height P r.1
local notation "M" => Memo P r saved
local notation "C" => Call (Shared P) M r.2.tail.length

def checkpoint (j : Nat) (c : C) : M :=
  ⟨c.memo.1,((NativeOrdinaryCallbackRuntime.install P r saved c.memo.1).call j c.memo.2 c.before.mail).1⟩

def calls (j : Nat) (cache : Cache P r saved) (world : Shared P) :=
  NativeOrdinaryWorldCalls.sweep (driver P r saved j) cache.items ⟨world,cache.opened,[],0,0,0,0⟩

theorem finished (seen : List Nat) (j : Nat) (c : C) (old : History P r saved seen c.memo) :
    History P r saved (seen++[j]) (checkpoint P r saved j c) := by
  obtain ⟨lo,events,chron,actual⟩ := old
  let frame := NativeOrdinaryExteriorHistory.frame P r saved j
  let received := NativeOrdinaryMailbox.receive P r c.memo.1 c.before.mail.bank c.before.mail.law frame.slice.lower
  unfold checkpoint
  refine ⟨lo,events++[(j,received)],?_,?_⟩
  · rw [List.map_append];exact List.Sublist.append chron (List.Sublist.refl [j])
  · rw [NativeOrdinaryOnlineService.snoc,←actual];rfl

local notation "I" => Fin (rows P).length
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length

theorem charged (taken rest : List (A×Nat)) (a : A) (k : I)
    (occurred : taken++(a,k.val)::rest=NativeOrdinaryTicketDispatch.stream P) :
    let packet := entry P k
    let j := a.val-(offsets P).get k
    let st := execute P taken
    ∀c∈calls P packet (registered P k) j (st.caches.read k) st.shared,
      NativeOrdinaryDistributedAccount.Receipt P packet (registered P k)
        (checkpoint P packet (registered P k) j c) := by
  let packet := entry P k
  let j := a.val-(offsets P).get k
  let seen := taken.filterMap (NativeOrdinaryDistributedTickets.read P k)
  let d := driver P packet (registered P k) j
  let st := execute P taken
  let old := st.caches.read k
  have allowed := NativeOrdinaryDistributedHistory.licensed P packet (registered P k) seen j
  dsimp only
  intro c selected
  have history := NativeOrdinaryWorldCalls.backed d (History P packet (registered P k) seen) allowed.first old.items
    ⟨st.shared,old.opened,[],0,0,0,0⟩ (NativeOrdinaryDistributedHistory.actual P taken k) c selected
  obtain ⟨lo,events,chron,eq⟩ := finished P packet (registered P k) seen j c history
  apply NativeOrdinaryDistributedAccount.of_history
  refine ⟨lo,events,chron.trans ?_,eq⟩
  rw [←NativeOrdinaryDistributedTickets.history P k,←occurred,List.filterMap_append]
  have same : NativeOrdinaryDistributedTickets.read P k (a,k.val)=some j := by simp [NativeOrdinaryDistributedTickets.read,j]
  rw [List.filterMap_cons,same]
  exact List.Sublist.append (List.Sublist.refl seen) (List.Sublist.cons_cons _ (List.nil_sublist _))

end UndirectedSSSP.NativeOrdinaryDistributedCalls
