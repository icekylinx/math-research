import NativeLargeFreshExports
import NativeOrdinaryCallbackRuntime

/-! Install the two-log child operator inside an actual materialized large-shell atom. The parent supplies one frame at a time and retains the returned resident. Emission reads only the new retirement prefix. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeResident
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeSubatoms (Node state)
open NativeLargeSubatomGraph (block graph connected)
open NativeLargeServiceCaps (gate ceiling)
open NativeLargeServiceLedger (Clock)
open NativeOrdinaryService (Receipt)
open NativeLargeExteriorReceipts (Deposit)
open NativeClockMachine (Frame)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
set_option maxHeartbeats 1400000
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
variable {r : Fin (4*n)} {t : Node n m} (stored : (state p pos out).trees.get r=some t)
variable (C : Nat) (positive : 0<C)
local notation "part" => block p pos out stored
local notation "edges" => graph p pos out stored
local notation "con" => connected p pos out stored
local notation "start" => (⟨0,(part).positive⟩ : Fin (part).size)
variable (clock : Clock (gate p pos out stored) (ceiling edges))
local notation "q" => clock.width
local notation "pos_" => clock.positive
local notation "span" => NativeLargeServiceLedger.span p pos out stored clock
local notation "G" => OriginalSSSP.Graph es
local notation "K" => NativeLargeServiceLedger.Handles p pos out stored
local notation "pts" => NativeSubatomPositiveRoutes.anchors edges con start j
local notation "home" => NativeLargeServiceLedger.originalSite p pos out stored
local notation "point" => home ∘ (pts).site
local notation "head_" => NativeSubatomBusinessRows.handle edges con start j (LocalCopies.native start .inward)
local notation "physical" => OriginalSSSP.Graph edges
local notation "rows_" => NativeSubatomBusinessRows.wires edges con start j
local notation "tree" => NativeClippedDiscovery.tree edges q con start j C positive pos_
local notation "all_" => NativeClippedDiscovery.complete edges q con start j C positive pos_
local notation "code" => NativeOrdinaryService.compile edges con start j C positive q pos_ span
local notation "session" => NativeOrdinaryService.Session edges con start j C positive q pos_ span
local notation "ready" => NativeOrdinaryService.Ready edges con start j C positive q pos_ span
local notation "normal" => NativeOrdinaryService.step edges con start j C positive q pos_ span
local notation "Rec" => Receipt G s point
local notation "fund" => PhysicalBusiness.Feasible G s point
local notation "table" => NativeLargeExteriorRows.table p pos out stored
local notation "cost" => fun (i : K) => ((table).get i).length
local notation "wire" => NativeLargeServiceLedger.wired p pos out stored
local notation "exports" => NativeLargeExteriorReceipts.outgoing p pos out stored

abbrev Resident := NativeOrdinaryCallbackRuntime.Checkpoint session ready
  (fun st => fund st.state.store.machine.body.physical.direct)
  (fun st => NativeLargeFreshExports.weight cost st.state.samples)
local notation "R" => Resident p pos out stored C positive clock

structure Driver (M L D : Type) (width : ℝ) where
  openAt : ℝ→ℝ→M
  call : Frame width→M→List L→M × List D

def advance (step : session→Frame (q:ℝ)→List Rec→session)
    (law : ∀st f ds,step st f ds=normal st f (ds.map Receipt.toSeed))
    (send : (tag : K) → (d : ℝ≥0) → OriginalOutput.OriginalWalk G s (point tag) d → List (Deposit es s))
    (paid : ∀a d w,(send a d w).length≤cost a) (f : Frame (q:ℝ)) (last : R) (ds : List Rec) : R × List (Deposit es s) := by
  let next := step last.resident f ds
  have same : next=normal last.resident f (ds.map Receipt.toSeed) := law _ _ _
  have ok : ready next := same.symm ▸ NativeOrdinaryService.step_valid edges con start j C positive q pos_ span last.resident f _ last.valid
  have sound : fund next.state.store.machine.body.physical.direct := same.symm ▸
    NativeOrdinaryServiceSound.step edges con start j C positive q pos_ span wire last.resident f ds last.valid last.sound
  let news := NativeOrdinaryArchiveReceipts.fresh last.resident.state.samples next.state.samples
  have origin : next.state.samples=news++last.resident.state.samples ∧ ∀e∈news,fund e.before.direct := by
    dsimp only [news]
    rw [same]
    exact NativeOrdinaryArchiveReceipts.read edges con start j C positive q pos_ span wire last.resident f ds last.valid last.sound
  let sent := NativeLargeFreshExports.emit send news origin.2
  have add := NativeLargeFreshExports.charged send cost paid news origin.2
  have budget : last.issued+sent.length≤NativeLargeFreshExports.weight cost next.state.samples := by
    rw [origin.1,NativeLargeFreshExports.append]
    exact (Nat.add_le_add last.bounded add).trans_eq (Nat.add_comm _ _)
  exact (⟨next,ok,sound,last.issued+sent.length,budget⟩,sent)

def install : Driver R Rec (Deposit es s) (q:ℝ) :=
  let physical_ := physical
  let sites := (pts).site
  let wires := rows_
  let root := fun _ : K => (0:Nat)
  let head := head_
  let tape := NativeOrdinaryAddresses.slots tree all_
  let name := some ∘ (tree).name mark
  let addr := NativeOrdinaryAddresses.address tree all_
  let directory := NativeOrdinaryMeteredJob.prepare physical_ sites wires root 0 head
  let algorithm := code
  let begin_ := fun lo hi =>
    (⟨NativeOrdinaryService.enter edges con start j C positive q pos_ lo hi,
      some (NativeColdProgram.fresh algorithm.depth algorithm.program lo),⟨0,0⟩⟩ : session)
  let initial := fun lo hi => (⟨begin_ lo hi,⟨⟨List.nodup_nil,fun _ h => by cases h⟩,rfl,rfl⟩,
    (fun _ _ h => by cases h),0,Nat.zero_le _⟩ : R)
  let step := fun st f (ds : List Rec) => NativeOrdinaryService.advance physical_ sites wires root 0 head name addr tape directory algorithm q st f (ds.map Receipt.toSeed)
  let send := exports
  ⟨initial,advance p pos out stored C positive clock step (fun _ _ _ => rfl) send
    (fun a d w => (NativeLargeExteriorReceipts.paid p pos out stored a d w).le)⟩

theorem resumed (f : Frame (q:ℝ)) (last : R) (ds : List Rec) :
    let next := (install p pos out stored C positive clock).call f last ds
    next.1.resident=normal last.resident f (ds.map Receipt.toSeed) ∧
    next.1.issued=last.issued+next.2.length := ⟨rfl,rfl⟩

theorem lifetime (last : R) :
    last.issued≤(NativeLargeExteriorRows.entries p pos out stored).length ∧
    last.resident.counts.rows≤2*(8*(NativeLargeInternalRows.rows p pos out r).length+4*(part).size) ∧
    last.resident.counts.tests≤8*(NativeLargeInternalRows.rows p pos out r).length+4*(part).size := by
  refine ⟨last.bounded.trans ?_,NativeOrdinaryService.writer_bounds edges con start j C positive q pos_ span last.resident last.valid⟩
  exact NativeLargeFreshExports.stock _ _ _ last.valid.1.1

end UndirectedSSSP.NativeLargeResident
