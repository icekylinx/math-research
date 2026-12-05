import NativeAssignedMountedObservations
import NativePreparedQuotedScalarFlow
import NativeGraftLowClocks

/-! The actual assigned/promoted host wake supplies every chosen low-site
callback. The emitted batch and the paid clock test are taken directly
from its mounted operation record. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace UndirectedSSSP.NativeAssignedMountedLowClocks
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeRoles (Address)
open NativeCopiedRows (Copy)
open NativeMemoryJobs (Handle capacity)
open NativeOldRegistration (base)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {limit : Nat} {p : Prepared q (seed q limit) (back q limit)}
  {index : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε) (η : ℝ)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "K" => capacity q D
local notation "par" => NativeRadialCompiler.parameters N
local notation "G" => geometry q par
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "fibers" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "cfg" => NativeAssignedMountedService.configuration fees f eps η
local notation "L" => NativeAssignedMountedService.layout fees f eps η
open NativeFiberSelectedPaths (active path)
open NativeCopiedBoundary (label)
open NativeCopiedReceipts (compiled)
open NativeAssignedMountedObservations (Chosen native live)
variable (routing : NativeAssignedMountedService.Routing fees f eps η) (compare : DecidableLE ℝ)
local notation "O" => NativePreparedQuotedObservations.Seen q par D (cfg) routing compare
local notation "host" => NativeSoftDemand.Host G

theorem low (small : (ε:ℝ)≤16) {pick : Address N→Fin K}
    (chosen : Chosen fees f eps η pick) (v : Fin N) (j : Fin (G).bodyCount)
    (owned : (G).owner.get v=some j) (classified : (NativeSoftBudgets.classifier G (label q)).low v=true)
    (sender : O (native fees f eps pick ⟨host v,.hard⟩))
    (raw : sender.record.2.direct (native fees f eps pick ⟨host v,.hard⟩)=some (label q (host v)))
    (onTime : sender.record.1.key≤(label q (host v):ℝ)) :
    ∃y : O (native fees f eps pick ⟨v,.late⟩),
      y.record.1.key≤NativeSoftBudgets.lowLimit G (label q) v := by
  let src := native fees f eps pick ⟨host v,.hard⟩
  let dst := native fees f eps pick ⟨v,.late⟩
  let w : NativeRoles.Wake N := ⟨host v,v,((T).get v).envelope.beta⟩
  let price := label q (host v)
  have soft := NativeMemoryShort.owner_soft q par v j owned
  have gen : w∈NativeRoles.wakes T :=
    NativeRoles.wake_registered G v (by simpa only [NativeRoles.table_read] using soft)
  have selected : active q par (.host w) := ⟨gen,by
    have pos := NativeMemoryRegistration.soft q par v j owned
    exact ⟨by exact_mod_cast pos,(NativeSoftBudgets.classifier G (label q)).hosts v classified⟩⟩
  have reached := NativeFiberSelectedPaths.real q par (fibers) ε ⟨host v,.hard⟩
    (NativeBaseHardPaths.hard_real (NativeBaseSoftClocks.host_marked q par v))
  obtain ⟨r,left,right,record⟩ := chosen.2 (.host w) selected reached
  let target := NativeCopiedRows.fire T (L).placement dst
  let batch : PhysicalBusiness.Batch (OriginalRows.graph E) Copy.site :=
    ⟨src,.direct src.index.val,[.hostWake target w.beta]⟩
  have installed : batch∈(compiled L).batches := by
    have written := record.1
    rw [left,right] at written
    exact written
  have clock : NativeOldRegistration.test ((ε:ℝ)*w.beta) ((cfg).family.clock src) ((cfg).family.clock dst)=true := by
    have paid := record.2
    rw [left,right] at paid
    exact paid
  have fixed := ExteriorWrites.direct_source batch sender.record.1 sender.record.2 price
    (congrArg PhysicalBusiness.Donor.direct sender.address.symm) raw
  have effects := sender.root.effects
  have stored := effects.issued sender.sample sender.archived batch installed price fixed (.hostWake target w.beta)
    (List.mem_singleton_self _) target ((price:ℝ)+16*w.beta) rfl
  have diff : src≠dst := by
    intro eq
    cases congrArg (fun a : Handle q D => a.role.role) eq
  have nn : 0≤w.beta := NativeDelays.cached_beta_nonneg G v
  have due : (price:ℝ)+16*w.beta≤NativeSoftBudgets.lowLimit G (label q) v :=
    NativeSoftBudgets.wake_scalar (label q) classified (NativeBaseHigh.paper_caps q v j owned)
  exact NativePreparedQuotedScalarFlow.actual q par D (cfg) routing compare sender dst diff
    (live fees f eps η chosen _) (NativeBaseSoftClocks.late_real soft)
    sender.sample sender.archived le_rfl sender.root_id _ stored ((ε:ℝ)*w.beta)
    (mul_nonneg ε.coe_nonneg nn) clock _ due
    ((add_le_add onTime (mul_le_mul_of_nonneg_right small nn)).trans due)

end UndirectedSSSP.NativeAssignedMountedLowClocks
