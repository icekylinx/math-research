import NativeQuotedRouting
import NativeQuotedSourceSeed
import NativeQuotedPrices

/-! Correctness with independently prepared certified root itineraries.

 The registered source ticket of the scoped physical execution fires
at exact time zero and reads the initial direct zero from its actual
archived callback snapshot. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
namespace UndirectedSSSP.NativeQuotedGraftSource
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Handle Forest capacity)
open NativeMemoryRegistration (raw)
open NativeQuotedObservations (Seen)
open NativeQuotedForestAgenda (run)
open NativeCopiedRows (Copy)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
open NativeGraftPassivePrices (delta epsilon positive)
open NativeGroupedSolve (geometry)
variable (q : mask.Quotient) (limit : NativeGraftWords.ServiceForest)
local notation "P0" => NativeRadialCompiler.parameters q.addresses.size
local notation "G0" => geometry q P0
local notation "F" => NativeGraftWords.forest q limit delta positive
variable (routing : NativeQuotedRouting.Family q (NativeRadialCompiler.parameters q.addresses.size)
  (NativeGraftWords.forest q limit delta positive) delta epsilon 0)
variable (compare : DecidableLE ℝ)
local notation "actual" => raw q P0 F delta epsilon 0
local notation "zero" => (0 : Fin (capacity q F))
local notation "cap" => capacity q F

theorem source :
    ∃x : Seen q P0 F delta epsilon 0 routing compare (actual).source, x.record.2.direct (actual).source=some 0 ∧ x.record.1.key=0 := by
  let a : Copy q.addresses.size cap := ⟨⟨q.source,.hard⟩,zero⟩
  have occupied := NativeGraftWords.occupied q limit delta positive a.role
  have live : NativeMarkedFiberJobs.live (F).count (F).names a=true := decide_eq_true occupied
  have enabled := (NativeMemoryCopies.native_live G0 (NativeMemoryRegistration.prior q P0 F delta zero).placement
    (NativeMemoryJobs.scope q P0 F delta epsilon) a live).1
  have on : (actual).placement.live (actual).source=true := enabled
  have marked : ((NativeRoles.table G0).get q.source).hard=true := by
    rw [NativeRoles.table_read]
    exact HardeningPipeline.source_hard (NativeGroupedSolve.prepared q P0) (NativeGroupedSolve.positive q)
      (P0).blockPositive (P0).half (P0).halfPositive (P0).candidate (P0).comparable (P0).guard
  have real : NativeBaseJobs.real (NativeRoles.table G0) (actual).source.role=true := by
    change NativeBaseJobs.real (NativeRoles.table G0) a.role=true
    simp [a,NativeBaseJobs.real,NativeRoles.Role.real,NativeRoles.available,marked]
  have hot : GraphForest.rootEnabled (actual).seeds (run q P0 F delta epsilon 0 routing compare).book ((actual).placement.root (actual).source)=true :=
    (GraphActivation.enabled_iff ..).mpr (.inl List.mem_cons_self)
  obtain ⟨x⟩ := NativeQuotedObservations.live q P0 F delta epsilon 0 routing compare _ on real hot
  have upper := NativeQuotedForce.force_upper x
  change x.record.1.key≤((NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q P0)).get q.source:ℝ) at upper
  rw [NativeCopiedCalibration.upper_source,NNReal.coe_zero] at upper
  have floor := NativeQuotedPrices.Seen.lower (NativeCopiedBoundary.label q) (NativeCopiedBoundary.metric q) x
  change (NativeCopiedRows.baselines G0 (NativeCopiedBoundary.label q) (NativeCopiedBoundary.metric q) (2*capacity q F)).baseline x.record.1.address≤x.record.1.key at floor
  rw [x.address,NativeCopiedRows.baseline_eq] at floor
  change (NativeRoles.baselines G0 (NativeCopiedBoundary.label q) (NativeCopiedBoundary.metric q)).baseline
    (⟨q.source,.hard⟩ : NativeRoles.Address q.addresses.size).index.val≤_ at floor
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index] at floor
  change ((NativeCopiedBoundary.label q q.source : ℝ≥0):ℝ)≤_ at floor
  have atSource := (NativeCopiedBoundary.potential q).source
  rw [atSource,NNReal.coe_zero] at floor
  exact ⟨x,(NativeQuotedSourceSeed.actual (q:=q) (p:=P0) (D:=F) (δ:=delta) (ε:=epsilon) (slot:=zero) compare).2 _ x.logged.sample,le_antisymm upper floor⟩

end UndirectedSSSP.NativeQuotedGraftSource
