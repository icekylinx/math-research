import NativeOrdinaryDistributedSweep
import NativeOrdinaryTicketDispatch

/-! Execute the full SCC-ordered sparse packet ticket stream with persistent
physical child clocks, original-vertex mailboxes and shared piece banks. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDistributedAgenda
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryWorldBanks (Pages pages)
open NativeOrdinaryDistributedSweep (Shared PacketCode)
variable {n m h : Nat} (P : Input n m h)
set_option maxHeartbeats 300000
set_option quotPrecheck false
local notation "K" => (rows P).length
local notation "Agenda" => NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)
local notation "A" => Fin (Agenda).length
local notation "I" => Fin K

def entry (k : I) := ((rows P).toArray.toVector).get k

theorem entry_at (k : I) : entry P k=(rows P).get k := rfl

theorem registered (k : I) : entry P k∈rows P := entry_at P k ▸ List.get_mem _ k

abbrev Cache (k : I) := NativeOrdinaryDistributedSweep.Cache P (entry P k) (registered P k)

structure Machine (World Bank : Type) where
  shared : World
  caches : Bank

abbrev Runtime := Machine (Shared P) (Pages (Cache P))

def plans : Pages (fun k : I => PacketCode (Cache P k) (Shared P)) :=
  let roster := (rows P).toArray.toVector
  pages (fun k : I => NativeOrdinaryDistributedSweep.compile P (roster.get k) (registered P k))

def offsets := (rows P).toArray.toVector.map (NativeOrdinaryAgendaTickets.base P)

def initial (code : Pages (fun k : I => PacketCode (Cache P k) (Shared P))) : Runtime P :=
  ⟨NativeOrdinaryDistributedSweep.boot P,pages (fun k => (code.read k).fresh)⟩

def visit (code : Pages (fun k : I => PacketCode (Cache P k) (Shared P))) (begins : Vector Nat K)
    (a : A) (slot : Nat) (s : Runtime P) : Runtime P :=
  if active : slot<K then
    let k : I := ⟨slot,active⟩
    let j := a.val-begins.get k
    let out := (code.read k).tick j (s.caches.read k) s.shared
    ⟨out.2,s.caches.write k out.1⟩
  else s

def run : Runtime P :=
  let code := plans P
  NativeOrdinaryTicketDispatch.run P (visit P code (offsets P)) (initial P code)

theorem ordinal (a : A) (k : I) (scheduled : k.val∈(NativeOrdinaryAgendaTickets.queue P).get a) :
    NativeOrdinaryAgendaTickets.decode P (entry P k) a=some (a.val-NativeOrdinaryAgendaTickets.base P (entry P k)) := by
  have at_ : (rows P)[k.val]?=some (entry P k) := List.getElem?_eq_getElem k.isLt
  obtain ⟨j,hit⟩ := (NativeOrdinaryAgendaTickets.subscribed P (entry P k) k.val at_ a).mp scheduled
  have eq := (NativeOrdinaryAgendaTickets.decodes P (entry P k) a j).mp hit
  rw [eq.1,Nat.add_sub_cancel_left];exact hit

end UndirectedSSSP.NativeOrdinaryDistributedAgenda
