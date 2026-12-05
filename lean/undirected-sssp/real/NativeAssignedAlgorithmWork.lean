import NativeAssignedAlgorithmCounts
import NativeAssignedMountedAnchorWork

/-! Charge the failed probes returned by the same fused home execution
that produces the output. Its journal stores the count for each root at
that root's actual incoming book. The remaining weighted path sum and
the donor/template costs are retained explicitly. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeAssignedAlgorithmWork
open scoped NNReal
open ExecutableFrontend (InputEdges)
open NativeGraftPassivePrices (delta epsilon positive)
variable {n m : Nat} (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat)
local notation "q" => (ExecutableFrontend.sourceMask es s).quotient
local notation "N" => (q).addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "D" => NativeAssignedGraftChoice.forest (q) limit
local notation "cfg" => NativeAssignedGraftChoice.configuration (q) limit
local notation "L" => NativeAssignedGraftChoice.layout (q) limit
local notation "fees" => NativeMemoryGraft.prices (q) delta
local notation "forest" => NativeGraftedClocks.run (q) limit delta
local notation "route" => NativeAssignedAlgorithm.routes es s limit

def purchases := NativeAssignedMountedAnchorWork.work (fees) (forest) positive epsilon

theorem purchase_bound : purchases es s limit≤67149952*n :=
  (NativeAssignedMountedAnchorWork.purchases (fees) (forest) positive epsilon).trans
    (Nat.mul_le_mul_left 67149952 (q).addresses.size_le)

def routePreparation :=
  purchases es s limit+NativeAssignedMountedAnchorWork.siteReads (fees) (forest) positive epsilon+N

theorem route_preparation : routePreparation es s limit≤69144449*n :=
  (NativeAssignedMountedAnchorWork.joins_and_sites (fees) (forest) positive epsilon).trans
    (Nat.mul_le_mul_left 69144449 (q).addresses.size_le)

def paths : ℝ :=
  ((L).jobs.map (NativeAssignedMountedAnchorWork.bill (fees) (forest) positive epsilon)).sum

variable (compare : DecidableLE ℝ)

theorem journal :
    (NativeAssignedAlgorithm.run es s limit compare).carry.failed=
      ((NativeAssignedAlgorithm.run es s limit compare).opened.map
        (NativePreparedQuotedProbeJournal.count (q) (P) (D) (cfg) (route))).sum :=
  NativeSoftBodyHomeAgenda.actual_probes (q) (P) (D) (cfg) (route) compare

theorem probes :
    ((NativeAssignedAlgorithm.run es s limit compare).carry.failed:ℝ)≤
      23269120*(n:ℝ)+48*paths es s limit := by
  have counted := journal es s limit compare
  have charged := NativeAssignedMountedAnchorWork.probes (fees) (forest) positive epsilon compare
  have physical :
      ((NativeAssignedAlgorithm.run es s limit compare).carry.failed:ℝ)≤
        23269120*(N:ℝ)+48*paths es s limit := by
    rw [counted,(NativeAssignedAlgorithm.archive es s limit compare).1]
    exact charged
  have size : (N:ℝ)≤(n:ℝ) := by exact_mod_cast (q).addresses.size_le
  exact physical.trans (add_le_add_right (mul_le_mul_of_nonneg_left size (by norm_num)) _)

theorem row_scans :
    (NativeAssignedAlgorithm.run es s limit compare).carry.rowReads=0 :=
  NativeSoftBodyHomeAgenda.no_row_scan (q) (P) (D) (cfg) (route) compare

theorem retained :
    let out := NativeAssignedAlgorithm.run es s limit compare
    out.carry.replay.retained.raw.revisits=0 ∧ out.carry.replay.retained.raw.futureRevisits=0 ∧
      out.carry.templateCells=out.carry.launched*
        ((NativeGroupedSolve.geometry (q) (P)).bodyCount*
          (8*N*(2*NativeMemoryJobs.capacity (q) (D)))) :=
  NativeSoftBodyHomeAgenda.observed (q) (P) (D) (cfg) (route) compare

end UndirectedSSSP.NativeAssignedAlgorithmWork
