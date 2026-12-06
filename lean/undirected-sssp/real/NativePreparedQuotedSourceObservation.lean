import NativePreparedQuotedSource
import NativePreparedQuotedPrices
import NativePreparedQuotedForce

/-! The configured agenda actually observes its live source at key zero.
The upper bound is the source calibration; the lower bound is inherited
from the metric invariant of the executed archive. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativePreparedQuotedSourceObservation
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativePreparedQuotedObservations (Seen)
open NativePreparedQuotedAgenda (run)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (cfg : NativePreparedQuotedLayout.Configuration q p D)
  (routing : NativePreparedQuotedRouting.Family q p D cfg)
  (compare : DecidableLE ℝ)
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg

theorem source (on : (L).placement.live (L).source=true) :
    ∃x : Seen q p D cfg routing compare (L).source,
      x.record.2.direct (L).source=some 0 ∧ x.record.1.key=0 := by
  have marked : ((NativeRoles.table (geometry q p)).get q.source).hard=true := by
    rw [NativeRoles.table_read]
    exact HardeningPipeline.source_hard (NativeGroupedSolve.prepared q p)
      (NativeGroupedSolve.positive q) p.blockPositive p.half p.halfPositive
      p.candidate p.comparable p.guard
  have real : NativeBaseJobs.real (NativeRoles.table (geometry q p)) (L).source.role=true := by
    change NativeBaseJobs.real (NativeRoles.table (geometry q p)) ⟨q.source,.hard⟩=true
    simp [NativeBaseJobs.real,NativeRoles.Role.real,NativeRoles.available,marked]
  have hot : GraphForest.rootEnabled (L).seeds
      (run q p D cfg routing compare).book ((L).placement.root (L).source)=true :=
    (GraphActivation.enabled_iff ..).mpr (.inl List.mem_cons_self)
  obtain ⟨x⟩ := NativePreparedQuotedObservations.live q p D cfg routing compare _ on real hot
  have upper := NativePreparedQuotedForce.force_upper x
  change x.record.1.key≤((NativeCopiedCalibration.upper
    (NativeGroupedSolve.prepared q p)).get q.source : ℝ) at upper
  rw [NativeCopiedCalibration.upper_source,NNReal.coe_zero] at upper
  have floor := NativePreparedQuotedPrices.Seen.lower (NativeCopiedBoundary.label q)
    (NativeCopiedBoundary.metric q) x
  change (NativeCopiedRows.baselines (geometry q p) (NativeCopiedBoundary.label q)
    (NativeCopiedBoundary.metric q) (2*capacity q D)).baseline x.record.1.address≤x.record.1.key at floor
  rw [x.address,NativeCopiedRows.baseline_eq] at floor
  change (NativeRoles.baselines (geometry q p) (NativeCopiedBoundary.label q)
    (NativeCopiedBoundary.metric q)).baseline
      (⟨q.source,.hard⟩ : NativeRoles.Address q.addresses.size).index.val≤_ at floor
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index] at floor
  change ((NativeCopiedBoundary.label q q.source : ℝ≥0) : ℝ)≤_ at floor
  rw [(NativeCopiedBoundary.potential q).source,NNReal.coe_zero] at floor
  exact ⟨x,(NativePreparedQuotedSource.actual (q:=q) (p:=p) (D:=D) (cfg:=cfg)
    (routing:=routing) compare).2 _ x.logged.sample,le_antisymm upper floor⟩

end UndirectedSSSP.NativePreparedQuotedSourceObservation
