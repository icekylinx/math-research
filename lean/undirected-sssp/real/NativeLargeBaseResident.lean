import NativeLargeBasePorts

/-! Install a persistent base-case consumer at each nonrecursive shell
subatom. It owns one physical MST program and exports each real crossing
at most once from the sole native vertex handle of its tail. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeBaseResident
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeSubatoms (Node state)
open NativeLargeSubatomGraph (block graph connected)
open NativeLargeExteriorReceipts (Deposit)
open NativeLargeServiceLedger (Clock)
open NativeLargeServiceCaps (gate ceiling)
open NativeClockMachine (Frame)
open NativeOrdinaryService (Receipt)
open NativeOrdinaryAddresses (mark)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
variable {r : Fin (4*n)} {t : Node n m} (found : (state p pos out).trees.get r=some t)
variable (clock : Clock (gate p pos out found) (ceiling (graph p pos out found)))
set_option quotPrecheck false
set_option maxHeartbeats 1200000
local notation "part" => block p pos out found
local notation "edges" => graph p pos out found
local notation "con" => connected p pos out found
local notation "first_" => (⟨0,(part).positive⟩ : Fin (part).size)
local notation "positive_" => NativeLargeSubatomGraph.positive p pos out found
local notation "q" => clock.width
local notation "qp" => clock.positive
local notation "wires" => NativeLargeBasePorts.wires p pos out found
local notation "roads" => NativeLargeBasePorts.road p pos out found
local notation "Q" => Fin (part).size
local notation "G" => OriginalSSSP.Graph es
local notation "site" => NativeLargeServiceLedger.originalSite p pos out found
local notation "fund" => PhysicalBusiness.Feasible G s site
local notation "session" => NativeLargeBaseService.Session edges con first_ positive_ q qp wires
local notation "ready" => NativeLargeBaseService.Ready edges con first_ positive_ q qp wires
local notation "normal" => NativeLargeBaseService.step edges con first_ positive_ q qp wires
local notation "send" => NativeLargeBasePorts.outgoing p pos out found
local notation "fee" => fun a : Q => ((NativeLargeBasePorts.table p pos out found).get a).length
local notation "Rec" => Receipt G s site
local notation "D" => Deposit es s
local notation "B" => NativeLargeMailbox.Bank p pos out

abbrev Resident := NativeOrdinaryCallbackRuntime.Checkpoint session ready
  (fun st => fund st.state.store.machine.body.physical.direct) (fun st => NativeLargeFreshExports.weight fee st.state.samples)
local notation "R" => Resident p pos out found clock

def openAt (lo hi : ℝ) : R :=
  ⟨NativeLargeBaseService.openAt edges con first_ positive_ q qp wires lo hi,
    NativeLargeBaseService.opened edges con first_ positive_ q qp wires lo hi,(fun _ _ h => by cases h),0,le_rfl⟩

def advance (move : session→Frame (q:ℝ)→List Rec→session) (agrees : ∀st f ds,move st f ds=normal st f (ds.map Receipt.toSeed))
    (write : (a : Q)→(z : ℝ≥0)→OriginalOutput.OriginalWalk G s (site a) z→List D)
    (limit : ∀a z path,(write a z path).length≤fee a) (frame : Frame (q:ℝ)) (last : R) (ds : List Rec) : R × List D := by
  let next := move last.resident frame ds
  have eq : next=normal last.resident frame (ds.map Receipt.toSeed) := agrees _ _ _
  have valid : ready next := eq.symm ▸ NativeLargeBaseService.resumed edges con first_ positive_ q qp wires last.resident frame _ last.valid
  let news := NativeOrdinaryArchiveReceipts.fresh last.resident.state.samples next.state.samples
  have fresh : fund next.state.store.machine.body.physical.direct ∧ next.state.samples=news++last.resident.state.samples ∧
      ∀e∈news,fund e.before.direct := by
    dsimp only [news]
    rw [eq]
    exact NativeLargeBaseArchive.read edges con first_ positive_ q qp wires roads last.resident frame ds last.valid last.sound
  let sent := NativeLargeFreshExports.emit write news fresh.2.2
  have charged := NativeLargeFreshExports.charged write fee limit news fresh.2.2
  have bounded : last.issued+sent.length≤NativeLargeFreshExports.weight fee next.state.samples := by
    rw [fresh.2.1,NativeLargeFreshExports.append]
    exact (Nat.add_le_add last.bounded charged).trans_eq (Nat.add_comm _ _)
  exact (⟨next,valid,fresh.1,last.issued+sent.length,bounded⟩,sent)

def install : NativeLargeResident.Driver R Rec D (q:ℝ) :=
  let tree := NativeLargeBaseRoot.tree edges first_ (q:ℝ)
  let full := NativeLargeBaseRoot.complete edges first_ con (q:ℝ)
  let point := id (α:=Q)
  let own := fun _ : Q => (0:Nat)
  let tape := NativeOrdinaryAddresses.slots tree full
  let name := some ∘ tree.name mark
  let locate := NativeOrdinaryAddresses.address tree full
  let directory := NativeOrdinaryMeteredJob.prepare (OriginalSSSP.Graph edges) point wires own 0 first_
  let program := NativeLargeBaseService.compile edges con first_ positive_ q qp wires
  let run := NativeOrdinaryService.advance (OriginalSSSP.Graph edges) point wires own 0 first_ name locate tape directory program q
  let move := fun current f (ds : List Rec) => run current f (ds.map Receipt.toSeed)
  let external_ := send
  ⟨openAt p pos out found clock,advance p pos out found clock move (fun _ _ _ => rfl) external_
    (fun a z w => (NativeLargeBasePorts.volume p pos out found a z w).le)⟩

def callback (engine : NativeLargeResident.Driver R Rec D (q:ℝ)) (frame : Frame (q:ℝ)) (old : R) (bank : B) : R × B × List D :=
  let xs := (bank.read r).map (fun d => NativeLargeBasePorts.receive p pos out found d.val d.property frame.slice.lower)
  let next := engine.call frame old xs
  (next.1,NativeLargeMailbox.post p pos out next.2 (bank.write r []),next.2)

theorem counted (frame : Frame (q:ℝ)) (old : R) (bank : B) :
    let next := callback p pos out found clock (install p pos out found clock) frame old bank
    next.1.issued=old.issued+next.2.2.length := rfl

theorem lifetime (resident : R) : resident.issued≤(NativeLargeExteriorRows.crossings p pos out r).length :=
  resident.bounded.trans (NativeLargeFreshExports.stock _ _ _ resident.valid.1.1)

end UndirectedSSSP.NativeLargeBaseResident
