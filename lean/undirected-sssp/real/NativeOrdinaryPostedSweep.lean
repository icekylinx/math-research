import NativeOrdinaryOnlineService

/-! Run the piece's actual sparse range scan over its posted agenda rows
and read child histories from its native call trace. The work bounds
also apply to the last child invocation, whose memo can disappear. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPostedSweep
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryService (Receipt Seed)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option pp.maxSteps 3000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "Child" => Fin (r.2.tail.length+1)
variable (i : Fin (r.2.tail.length+1))
variable {T : Type} {t : MarkTree.Tree ℝ}
local notation "Outer" => NativeColdPhysical.State (Fin n) T t (NativeBranchPieceAccess.height P r.1)
local notation "M" => NativeOrdinaryOnlineService.Memo P r saved
variable (mail : (i : Fin (r.2.tail.length+1)) → NativeColdPhysical.State (Fin n) T t (NativeBranchPieceAccess.height P r.1) → List (NativeOrdinaryOnlineService.Incoming P r i))
variable (commit : (i : Fin (r.2.tail.length+1)) → NativeOrdinaryOnlineService.Resident P r saved i → NativeOrdinaryOnlineService.Resident P r saved i → NativeColdPhysical.State (Fin n) T t (NativeBranchPieceAccess.height P r.1) → NativeColdPhysical.State (Fin n) T t (NativeBranchPieceAccess.height P r.1))

local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "visits" => NativeOrdinaryOnlineService.service P r saved mail commit
local notation "H" => NativeBranchPieceAccess.height P r.1
local notation "cache" => NativeBranchPieceScan.Cache M H r.2.tail.length
local notation "Hit" => NativeCappedCallTrace.Call (Fin n) T M t H r.2.tail.length
local notation "backed" => NativeOrdinaryOnlineService.Backed P r saved
local notation "issued" => NativeOrdinaryOnlineService.Arrived P r saved mail
local notation "stored" => NativeOrdinarySparseCalls.Stored
local notation "ticks" => NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r)

def advance (j : Nat) (start : cache × Outer) : cache × Outer :=
  NativeBranchPieceScan.tick plan (frame j).nominal visits start.1 start.2

/-- This proof-side observation uses the exact same pivot policy and input state
as the sparse tick, including all preceding siblings' effects. -/
def calls (j : Nat) (start : cache × Outer) : List Hit :=
  let f := frame j
  NativeCappedCallTrace.frame (NativeColdForce.step (plan).slots #[] (plan).gaps (plan).child f) (plan).child
    (visits f) start.1.items start.1.opened start.2

local notation "step" => advance P r saved mail commit
local notation "hits" => calls P r saved mail commit

theorem frameLaw (j : Nat) (start : cache × Outer) (past : stored (backed j) start.1.items) :
    stored (backed (j+1)) (step j start).1.items ∧ ∀e∈hits j start,issued j e :=
  NativeOrdinarySparseCalls.frame _ _ _ _ _ _ (NativeOrdinaryOnlineService.licensed P r saved mail commit j)
    start.1.items start.1.opened start.2 past

def initial (outer : Outer) : cache × Outer := (NativeBranchPieceScan.fresh plan M,outer)
def past (j : Nat) (outer : Outer) := (List.range j).foldl (fun st k => step k st) (initial P r saved outer)

theorem ready (j : Nat) (outer : Outer) : stored (backed j) (past P r saved mail commit j outer).1.items := by
  induction j with
  | zero => intro k v h;cases List.mem_singleton.mp h
  | succ j ih =>
    rw [past,List.range_succ,List.foldl_append]
    exact (frameLaw P r saved mail commit j _ ih).1

/-- Reading a posted packet record takes the same step as its local ticket
ordinal. This equality is a projection of the globally ordered agenda. -/
theorem agenda (outer : Outer) :
    (NativeOrdinaryAgendaTickets.projection P r).foldl (fun st j => step j st) (initial P r saved outer)=
    past P r saved mail commit ticks outer := by
  rw [NativeOrdinaryAgendaTickets.chronological P r saved]
  rfl

theorem charged (j : Nat) (posted : j<ticks) (outer : Outer) (e : Hit)
    (called : e∈hits j (past P r saved mail commit j outer)) :
    let child := e.memo.index
    let applied := NativeOrdinaryOnlineService.invoke P r saved mail (frame j) e.memo e.before
    let a := NativeBranchDispatch.atom P ((NativeBranchPieceChildren.anchors P r).get child)
    let graph := NativeBranchLightGraph.input P a
    let code := NativeOrdinaryService.compile graph (NativeBranchLightGraph.connected P a)
      (NativeBranchAtomPrograms.start P a) 0 4 (by decide) (NativeOrdinaryPacketService.width P r saved)
      (plan).positive (NativeOrdinaryPacketService.spans P r saved child)
    e.memo.index=e.index ∧ ∃xs : List (Nat×List (NativeOrdinaryOnlineService.Incoming P r child)),
      (xs.map Prod.fst).Sublist (List.range (j+1)) ∧
      let measured := NativeOrdinaryPacketAccount.measured P r saved child e.memo.opening xs
      measured.1=(applied.state,applied.cache) ∧ NativeOrdinaryPacketLedger.Paid xs.length measured.2 code.depth code.program ∧
      applied.counts.rows≤2*(8*(NativeBranchLightGraph.ids P a).length+4*NativeBranchAtomPrograms.vertices P a) ∧
      applied.counts.tests≤8*(NativeBranchLightGraph.ids P a).length+4*NativeBranchAtomPrograms.vertices P a := by
  obtain ⟨atChild,xs,sub,ran⟩ := (frameLaw P r saved mail commit j _ (ready P r saved mail commit j outer)).2 e called
  refine ⟨atChild,xs,sub,?_⟩
  dsimp only
  rw [ran]
  exact ⟨NativeOrdinaryPacketAccount.executed P r saved _ _ xs,
    NativeOrdinaryPacketAccount.charged P r saved _ _ xs (sub.trans (List.range_sublist.mpr posted)),
    NativeOrdinaryPacketService.charged P r saved _ _ xs⟩

end UndirectedSSSP.NativeOrdinaryPostedSweep
