import NativeOrdinaryWorldCallBudget
import NativeOrdinaryDistributedCalls
import NativeOrdinaryDistributedProbeLedger

/-! Amortize each real row scan and test over its physical child's lifetime.
The debit is the difference of its two observed writer counters. Retired
children drop all unused credit at their last call. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDistributedWriterWork
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryDistributedSweep (Memo Cache Shared)
open NativeOrdinaryWorldFunding (pending unused)
open NativeOrdinaryWorldCalls (Call)
open NativeOrdinaryDistributedAgenda (entry registered plans offsets Runtime)
open scoped NNReal BigOperators
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 500000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "M" => Memo P r saved
local notation "C" => Fin (r.2.tail.length+1)
local notation "d" => NativeOrdinaryDistributedSweep.driver P r saved
local notation "code" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "calls" => NativeOrdinaryDistributedCalls.calls P r saved
local notation "after_" => NativeOrdinaryDistributedCalls.checkpoint P r saved

def extent (a : NativeBranchDispatch.Atom P) :=
  3*(8*(NativeBranchLightGraph.ids P a).length+4*NativeBranchAtomPrograms.vertices P a)
def quota (i : C) := extent P (NativeBranchDispatch.atom P ((NativeBranchPieceChildren.anchors P r).get i))
def used (mem : M) := mem.2.resident.counts.rows+mem.2.resident.counts.tests
def remaining (mem : M) := quota P r mem.1-used P r saved mem
def cost (j : Nat) (c : Call (Shared P) M r.2.tail.length) := used P r saved (after_ j c)-used P r saved c.memo

private theorem openAt (j : Nat) (p) : remaining P r saved ((d j).start p)=quota P r p.index := by
  change quota P r p.index-(((NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r saved) p.index).openAt p.key).resident.counts.rows+
    ((NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r saved) p.index).openAt p.key).resident.counts.tests)=_
  rw [NativeOrdinaryOnlineService.direct_at]
  exact Nat.sub_zero _

private theorem funded (j : Nat) (c : Call (Shared P) M r.2.tail.length) :
    cost P r saved j c+NativeOrdinaryWorldCallBudget.kept (d j) (remaining P r saved) c≤remaining P r saved c.memo := by
  let i := c.memo.1
  let a := NativeBranchDispatch.atom P ((NativeBranchPieceChildren.anchors P r).get i)
  let old := c.memo.2
  let debit := after_ j c
  let out := (NativeOrdinaryCallbackRuntime.install P r saved i).call j old c.before.mail
  let ds := NativeOrdinaryMailbox.receive P r i c.before.mail.bank c.before.mail.law (NativeOrdinaryExteriorHistory.frame P r saved j).slice.lower
  have order := NativeOrdinaryHandoff.order P r saved i old.resident j ds old.valid old.sound
  have recent : ∃fresh,out.1.resident.state.samples=fresh++old.resident.state.samples := ⟨_,order.1⟩
  have mono : used P r saved c.memo≤used P r saved debit := NativeOrdinaryService.writer_increases
    (NativeBranchLightGraph.input P a) (NativeBranchLightGraph.connected P a) (NativeBranchAtomPrograms.start P a) 0 4 (by decide)
    (NativeOrdinaryPacketService.width P r saved) (plan).positive (NativeOrdinaryPacketService.spans P r saved i)
    old.resident out.1.resident old.valid out.1.valid recent
  have bounds := NativeOrdinaryService.writer_bounds (NativeBranchLightGraph.input P a) (NativeBranchLightGraph.connected P a)
    (NativeBranchAtomPrograms.start P a) 0 4 (by decide) (NativeOrdinaryPacketService.width P r saved) (plan).positive
    (NativeOrdinaryPacketService.spans P r saved i) out.1.resident out.1.valid
  have cap : used P r saved debit≤quota P r i := by
    change out.1.resident.counts.rows+out.1.resident.counts.tests≤3*(8*(NativeBranchLightGraph.ids P a).length+4*NativeBranchAtomPrograms.vertices P a)
    omega
  let raw := (NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r saved) i).call j old c.before.mail
  have eq : raw=out := by dsimp only [raw,out];rw [NativeOrdinaryOnlineService.direct_at]
  change (used P r saved debit-used P r saved c.memo)+
    ((if raw.1.resident.cache.isSome then some (⟨i,raw.1⟩ : M) else none).map (remaining P r saved)).getD 0≤quota P r i-used P r saved c.memo
  rw [eq];split
  · change _+(quota P r i-used P r saved debit)≤_
    omega
  · change _+0≤_
    omega

def credit (st : Cache P r saved) := unused (quota P r) st.opened+pending (remaining P r saved) st.items
def debits (j : Nat) (st : Cache P r saved) (world : Shared P) := ((calls j st world).map (cost P r saved j)).sum

theorem tick (j : Nat) (st : Cache P r saved) (world : Shared P) :
    debits P r saved j st world+credit P r saved (((code).tick j st world).1)≤credit P r saved st := by
  let start : NativeOrdinaryWorldSweep.Acc (Shared P) M (NativeBranchPieceAccess.height P r.1) r.2.tail.length :=
    ⟨world,st.opened,[],0,0,0,0⟩
  let stop := NativeOrdinaryWorldSweep.sweep (d j) st.items start
  have balance := NativeOrdinaryWorldCallBudget.spent (d j) (remaining P r saved) (quota P r)
    (NativeOrdinaryDistributedProbeLedger.valid P r saved j) (openAt P r saved j) (cost P r saved j) (funded P r saved j) st.items start
  change debits P r saved j st world+unused (quota P r) stop.opened+pending (remaining P r saved) stop.reverse≤
    unused (quota P r) st.opened+0+pending (remaining P r saved) st.items at balance
  change _+(unused (quota P r) stop.opened+pending (remaining P r saved) stop.reverse.reverse)≤_
  have flip : pending (remaining P r saved) stop.reverse.reverse=pending (remaining P r saved) stop.reverse := by simp [pending,List.map_reverse,List.sum_reverse]
  rw [flip]
  exact (Nat.add_assoc ..).symm.le.trans (balance.trans_eq (by simp [credit]))

end UndirectedSSSP.NativeOrdinaryDistributedWriterWork
