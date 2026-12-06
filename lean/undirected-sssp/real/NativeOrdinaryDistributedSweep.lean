import NativeOrdinaryWorldSweep
import NativeOrdinaryZeroIngress

/-! Execute a positive ordinary packet against the shared piece split banks
and atom mailboxes. Every physical probe sees deposits from earlier sibling
visits, including before the right-hand range of a fresh split. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDistributedSweep
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryWorldBanks (Banks)
open NativeOrdinaryCallbackRuntime (Live Mail)
set_option quotPrecheck false
set_option maxHeartbeats 300000
variable {n m h : Nat} (P : Input n m h)

structure Shared where
  mail : Mail P
  banks : Banks P
  delivered : Nat := 0

def boot : Shared P :=
  let seeds := NativeOrdinaryZeroIngress.initial P
  ⟨seeds.1,seeds.2,0⟩

variable (r : Packet P) (saved : r∈rows P)
local notation "C" => Fin (r.2.tail.length+1)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "H" => NativeBranchPieceAccess.height P r.1
local notation "A" => Fin n
local notation "S" => Shared P
local notation "Engine" => NativeOrdinaryCallbackRuntime.Installed P r saved
local notation "Live_" => Live P r saved
abbrev Memo := (i : C) × Live_ i
local notation "M" => Memo P r saved
abbrev Cache := NativeBranchPieceScan.Cache M H r.2.tail.length

structure PacketCode (Memory World : Type) where
  fresh : Memory
  tick : Nat→Memory→World→Memory × World

def driver : Nat→NativeOrdinaryWorldSweep.Driver A S M H r.2.tail.length :=
  let p := plan
  let roster := NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r saved)
  let push := NativeOrdinaryWorldBanks.offer P
  let start := fun (v : NativeColdPivot.Pivot A H r.2.tail.length) => (⟨v.index,(roster v.index).openAt v.key⟩ : M)
  let call := fun (j : Nat) (_ : C) (mem : M) (s : S) =>
    let out := (roster mem.1).call j mem.2 s.mail
    let changed := out.2.2.foldl (fun banks d => push d banks) s.banks
    let keep := if out.1.resident.cache.isSome then some (⟨mem.1,out.1⟩ : M) else none
    (⟨out.2.1,changed,s.delivered+out.2.2.length⟩,keep)
  fun j =>
    let f := NativeBranchPieceScan.cell p ((j:ℝ)*p.width)
    let probe := fun range tags (z : S) =>
      let out := NativeColdForce.step p.slots #[] p.gaps p.child f range tags (z.banks.read r.1)
      ({z with banks:=z.banks.write r.1 out.physical},out.opened,out.pivot)
    ⟨p.child,probe,start,call j⟩

def compile : PacketCode (Cache P r saved) S :=
  let p := plan
  let configured := driver P r saved
  let tick := fun (j : Nat) (old : Cache P r saved) (s : S) =>
    let done_ := NativeOrdinaryWorldSweep.sweep (configured j) old.items ⟨s,old.opened,[],0,0,0,0⟩
    let kept := done_.reverse.reverse
    let result : Cache P r saved := ⟨done_.opened,kept,old.probes+done_.probes,old.starts+done_.starts,old.visits+done_.served⟩
    let bins := done_.state.banks
    let paid := NativeColdProgram.fee (bins.read r.1) (1+old.items.length+done_.served+kept.length)
    (result,{done_.state with banks:=bins.write r.1 paid})
  ⟨NativeBranchPieceScan.fresh p M,tick⟩

theorem initial : (compile P r saved).fresh=NativeBranchPieceScan.fresh plan M := rfl

end UndirectedSSSP.NativeOrdinaryDistributedSweep
