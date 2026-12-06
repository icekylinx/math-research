import NativeAssignedQuotedConfiguration
import NativePreparedQuotedPrices
import NativePreparedQuotedSource
import NativePreparedQuotedForce
import NativeAssignedCalibratedJobs
import NativeMountedMemorySlotBounds

/-! Execute the actual assigned/promoted mounted layout through a shared
indexed root agenda. The compiler, body index, writer table, observations
and original-input output all read this same physical family. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeAssignedMountedService
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (capacity)
open NativeCopiedRows (Copy)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {limit : Nat} {p : Prepared q (seed q limit) (back q limit)}
  {index : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε) (η : ℝ)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "K" => capacity q D
local notation "par" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q par
local notation "T" => NativeRoles.table (G)
local notation "E" => HardeningPipeline.edges q.numerical
local notation "inside" => NativeAssignedMountedRows.mounted_root fees f eps
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok N
local notation "micro" => NativeMemoryRegistration.micro q
local notation "positive" => NativeMemoryRegistration.micro_positive q

def configuration : NativePreparedQuotedLayout.Configuration q par D :=
  NativeAssignedQuotedConfiguration.configuration q par D ε 0 inside ε.coe_nonneg guard η micro positive

local notation "cfg" => configuration fees f eps η

abbrev layout := NativePreparedQuotedLayout.raw q par D (cfg)
abbrev program := NativePreparedQuotedLayout.program q par D (cfg)
abbrev Routing := NativePreparedQuotedRouting.Family q par D (cfg)

def execute (routing : Routing fees f eps η) (compare : DecidableLE ℝ) :=
  NativePreparedQuotedAgenda.run q par D (cfg) routing compare

theorem actual :
    program fees f eps η=NativeAssignedPromotedJobs.program q par D ε 0
      inside ε.coe_nonneg guard η micro positive := rfl

variable (routing : Routing fees f eps η) (compare : DecidableLE ℝ)
local notation "out" => execute fees f eps η routing compare

theorem physical : PhysicalBusiness.Sound (OriginalRows.graph (E)) q.source Copy.site
    (out).book.physical := (out).final_valid.1

theorem history : DirectReceipts.History (NativeCopiedReceipts.compiled (layout fees f eps η))
    (out).book := (out).final_valid.2

theorem source :
    (out).book.physical.direct (layout fees f eps η).source=some 0 :=
  (NativePreparedQuotedSource.actual (q:=q) (p:=par) («D»:=D) («cfg»:=cfg)
    (routing:=routing) compare).1

theorem archive_work :
    (out).checks+(out).serialChecks+(out).writes≤
      (layout fees f eps η).jobs.length+(out).opened.length+2*(out).book.offers.length := by
  have tested := (out).tested
  change (out).checks=(layout fees f eps η).jobs.length at tested
  have examined := (out).examined
  have growth := (out).growth
  change (out).book.offers.length=(out).writes+0 at growth
  omega

theorem registered_rows :
    (NativeCopiedRows.register (NativeRoles.operations (E) (T) (par).guard)
      (layout fees f eps η).placement (layout fees f eps η).permits).length≤
      16777216*q.packed.size := by
  let L := layout fees f eps η
  let ops := NativeRoles.operations (E) (T) (par).guard
  have total := NativeCopiedRows.register_count ops L.placement L.permits
  have rows : ops.length≤64*q.packed.size := NativeRoles.operations_size (T) (par).guard
  have lanes := NativeMountedMemorySlotBounds.doubled fees f eps
  calc
    _ ≤ ops.length*(2*K)*(2*K)*(2*K) := total
    _ ≤ (64*q.packed.size)*64*64*64 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul rows lanes) lanes) lanes
    _ = _ := by omega

def finish : OutputChecker.Arrays n m ℝ≥0 :=
  NativeQuotient.finish q (Vector.ofFn (NativeCopiedOutput.answer (c:=2*K)
    (E) (G).owner.get (out).book.physical))

end UndirectedSSSP.NativeAssignedMountedService
