import NativeAssignedAlgorithmBookWork
import NativeAssignedAlgorithmWork
import NativeSoftBodyLocalVolume

/-! Original input run using the compact resident banks. The returned
book is used for answer recovery. The body-local ticket count, measured
failed sweeps and root activation work belong to this same execution. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2600000
namespace UndirectedSSSP.NativeAssignedAlgorithmLocal
open scoped NNReal
open ExecutableFrontend (InputEdges)
open OriginalOutput (Valid IsDistance Reachable Walk UsesParent)
variable {n m : Nat} (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat)
local notation "q" => (ExecutableFrontend.sourceMask es s).quotient
local notation "P" => NativeRadialCompiler.parameters (q).addresses.size
local notation "D" => NativeAssignedGraftChoice.forest (q) limit
local notation "cfg" => NativeAssignedGraftChoice.configuration (q) limit
local notation "rte" => NativeAssignedAlgorithm.routes es s limit
variable (compare : DecidableLE ℝ)

def run := NativeSoftBodyLocalAgenda.run (q) (P) (D) (cfg) (rte) compare

theorem archive :
    (run es s limit compare).opened=(NativePreparedQuotedAgenda.run (q) (P) (D) (cfg) (rte) compare).opened ∧
      (run es s limit compare).book=(NativePreparedQuotedAgenda.run (q) (P) (D) (cfg) (rte) compare).book :=
  NativeSoftBodyLocalAgenda.projected (q) (P) (D) (cfg) (rte) compare

def labels : Vector (Option ℝ≥0) (q).addresses.size :=
  Vector.ofFn (NativeCopiedOutput.answer (c:=2*NativeMemoryJobs.capacity (q) (D))
    (HardeningPipeline.edges (q).numerical) (NativeGroupedSolve.geometry (q) (P)).owner.get
    (run es s limit compare).book.physical)

def solve := NativeQuotient.finish (q) (labels es s limit compare)

theorem output : solve es s limit compare=NativeAssignedGraftSolve.solve es s limit (rte) compare := by
  unfold solve labels
  rw [(archive es s limit compare).2]
  rfl

theorem checked : OutputChecker.check (solve es s limit compare) s=true := by
  rw [output];exact NativeAssignedGraftSolve.solve_checked es s limit (rte) compare

theorem certificate : Valid (ExecutableFrontend.inputGraph es) s (solve es s limit compare).output :=
  OutputChecker.sound (solve es s limit compare) s (checked es s limit compare)

theorem local_cells : (run es s limit compare).carry.templateCells≤896*n := by
  have compact := NativeSoftBodyLocalVolume.linear (q) (P) (D) (cfg) (rte) compare
  have tickets := NativeAssignedAlgorithmCounts.tickets es s limit
  have size := (q).addresses.size_le
  change (run es s limit compare).carry.numbers.writes≤896*n
  change (run es s limit compare).carry.numbers.writes≤
    2*(NativeCopiedReceipts.compiled (NativeAssignedGraftChoice.layout (q) limit)).tickets.length at compact
  omega

theorem retained :
    let out := run es s limit compare
    out.carry.rowReads=0 ∧ out.carry.replay.retained.raw.revisits=0 ∧
      out.carry.replay.retained.raw.futureRevisits=0 ∧ out.carry.templateCells≤896*n := by
  let out := run es s limit compare
  exact ⟨out.valid.noRowScan,out.valid.parked.1,out.valid.parked.2,local_cells es s limit compare⟩

theorem probes :
    ((run es s limit compare).carry.failed:ℝ)≤23269120*(n:ℝ)+48*NativeAssignedAlgorithmWork.paths es s limit := by
  have actual := NativeSoftBodyLocalAgenda.actual_probes (q) (P) (D) (cfg) (rte) compare
  have old := NativeAssignedAlgorithmWork.journal es s limit compare
  have same := (archive es s limit compare).1.trans (NativeAssignedAlgorithm.archive es s limit compare).1.symm
  change (run es s limit compare).carry.failed=((run es s limit compare).opened.map _).sum at actual
  rw [same,←old] at actual
  exact (congrArg (fun k : Nat => (k:ℝ)) actual).le.trans (NativeAssignedAlgorithmWork.probes es s limit compare)

theorem activation :
    let out := run es s limit compare
    out.checks+out.serialChecks+out.writes≤3112*n+2*out.book.offers.length := by
  let out := run es s limit compare
  have bound := (NativePreparedQuotedRunCounts.jobs (q) (P) (D) (cfg)).trans
    ((NativeAssignedAlgorithmCounts.roots es s limit).trans (Nat.mul_le_mul_left 1556 (q).addresses.size_le))
  have checked := out.tested
  have opened : out.opened.length≤1556*n := by
    rw [(archive es s limit compare).1]
    exact (NativePreparedQuotedRunCounts.entered (q) (P) (D) (cfg) (rte) compare).trans
      ((NativeAssignedAlgorithmCounts.roots es s limit).trans (Nat.mul_le_mul_left 1556 (q).addresses.size_le))
  have growth : out.writes=out.book.offers.length := by
    simpa only [GraphForest.initial,List.length_nil,Nat.zero_add] using out.growth.symm
  have serial := out.examined
  omega

end UndirectedSSSP.NativeAssignedAlgorithmLocal
