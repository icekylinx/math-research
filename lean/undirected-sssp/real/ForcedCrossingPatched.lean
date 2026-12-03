import ForcedCrossingEndToEnd
import NativePatchedForest

/-! Run the forced soft-to-soft crossing through the online patched
tournaments, shared writer buckets, and indexed archive across all seven
ordered roots. -/

noncomputable section

namespace UndirectedSSSP.ForcedCrossingPatched

open scoped NNReal
open ForcedCrossingRegression (numbered)
open NativeRoles (Address)
open NativeSelectedPaths (hard entry)
open ForcedCrossingJobs (Ticket Vertex placement context)
open ForcedCrossingEndToEnd (geometry)

variable {W G A multiplier : ℝ≥0}
variable {k : Nat} {p : OriginalMarks.Prepared (numbered W) (0 : Vertex) k}

private abbrev addressing := IndexedPassiveRetirement.roleAddresses (0 : Vertex)

def install (geom : HardeningPipeline.Geometry (numbered W) p) (factor : ℝ≥0) :
    List (NativePatchedForest.Job addressing (context geom factor).rows Ticket 7
      (8*7) (context geom factor).rows.batches.length) :=
  let rows := (context geom factor).rows
  let shared := DualIndexedForest.prepare geom placement rows
  (List.finRange 7).map fun v =>
    let current := ForcedCrossingJobs.job geom v
    ⟨⟨current,v,rfl⟩,NativePatchedCallback.setup current.location rows addressing,rfl,
      DualIndexedForest.writer shared current.location.ports
        (DualIndexedForest.templates_ports geom placement v.val (fun _ => 0))⟩

@[simp] theorem original_jobs (geom : HardeningPipeline.Geometry (numbered W) p) (factor : ℝ≥0) :
    (install geom factor).map NativePatchedForest.Job.original = ForcedCrossingJobs.jobs geom := by
  simp [install,ForcedCrossingJobs.jobs,List.map_map,Function.comp_def,NativePatchedForest.Job.original]

def replay (compare : DecidableLE ℝ) (geom : HardeningPipeline.Geometry (numbered W) p) (factor : ℝ≥0) :
    NativeRootForest.Result Ticket Ticket :=
  (NativePatchedForest.run addressing compare (IndexedRootForest.roleRoots (0 : Vertex) placement)
    (context geom factor).rows (ForcedCrossingJobs.indexed_registered geom factor)
    (context geom factor).seeds (install geom factor) (GraphForest.initial (hard (0 : Vertex)))
    (by simp [IndexedRootForest.RoutedArchive,GraphForest.initial])
    (by simp [NativePatchedForest.Clocked,GraphForest.initial])).output

theorem replay_exact (compare : DecidableLE ℝ) (geom : HardeningPipeline.Geometry (numbered W) p)
    (factor : ℝ≥0) : replay compare geom factor = (context geom factor).run := by
  rw [replay,NativePatchedForest.run_initial_exact,original_jobs]
  rfl

variable (long : 1 ≤ W) (scale : ℝ≥0 → ℝ≥0)

/-- Recover original edge IDs from the bank produced by patched execution. -/
def solve (compare : DecidableLE ℝ) (factor : ℝ≥0) : OutputChecker.Arrays 7 6 ℝ≥0 :=
  let geom := geometry (G := G) (A := A) (multiplier := multiplier) long scale
  let physical := (replay compare geom factor).book.physical
  let edges := HardeningPipeline.edges (numbered W)
  let labels := HandledBodyAssembly.assemble edges
    (fun v => physical.exterior (entry v)) (fun v => physical.direct (hard v)) geom.owner.get
  TightTreeRecovery.finish edges 0 (Vector.ofFn labels)

theorem solve_exact (compare : DecidableLE ℝ) (factor : ℝ≥0) :
    solve (G := G) (A := A) (multiplier := multiplier) long scale compare factor =
      ForcedCrossingEndToEnd.solve (G := G) (A := A) (multiplier := multiplier) long scale compare factor := by
  simp only [solve,ForcedCrossingEndToEnd.solve,replay_exact,ForcedCrossingEndToEnd.indexed_exact]

theorem solve_checked (bridge : 4*G < W) (compare : DecidableLE ℝ) (factor : ℝ≥0) :
    OutputChecker.check (solve (G := G) (A := A) (multiplier := multiplier) long scale compare factor) 0 = true := by
  rw [solve_exact]
  exact ForcedCrossingEndToEnd.solve_checked long scale bridge compare factor

theorem second_entry (bridge : 4*G < W) (compare : DecidableLE ℝ) (factor : ℝ≥0) :
    (replay compare (geometry (G := G) (A := A) (multiplier := multiplier) long scale) factor).book.physical.exterior
      (entry 2) = some (1+W) := by
  rw [replay_exact,← ForcedCrossingEndToEnd.indexed_exact long scale compare factor]
  exact ForcedCrossingEndToEnd.second_entry long scale bridge compare factor

theorem labels_exact (bridge : 4*G < W) (compare : DecidableLE ℝ) (factor : ℝ≥0) (v : Vertex) :
    (solve (G := G) (A := A) (multiplier := multiplier) long scale compare factor).labels.get v =
      some (ForcedCrossingRegression.distance W v) := by
  rw [solve_exact]
  exact ForcedCrossingEndToEnd.labels_exact long scale bridge compare factor v

end UndirectedSSSP.ForcedCrossingPatched
