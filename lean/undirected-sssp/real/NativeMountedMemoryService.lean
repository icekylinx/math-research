import NativeMountedMemoryDispatch
import NativeMountedMemorySlotBounds
import NativeCappedMemoryForest
import NativeGraftPassivePrices

/-! A concrete capped run on the twice-relocated ordinary/subatom
forest. Every root uses the real priority retirement, carried quote
index and actual archive of earlier roots. The hard source starts at
the first occupied old slot on its native lane. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemoryService
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeCopiedRows (Copy)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeMemoryRegistration (raw)
set_option quotPrecheck false
set_option maxHeartbeats 800000

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "K" => NativeMemoryJobs.capacity q D
local notation "par" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q par
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical

theorem begins (a : NativeRoles.Address N) : NativeMarkedFiberJobs.live (D).count (D).names ⟨a,0⟩=true := by
  obtain ⟨i,x,named⟩ := NativeMountedMemoryCoverage.role_covered fees f eps a
  obtain ⟨j,on,_⟩ := NativeMountedMemoryCoverage.slot D i x a named
  apply decide_eq_true
  exact (Nat.zero_le j.val).trans_lt (of_decide_eq_true on)

variable (η : ℝ)
abbrev layout := raw q par D ε η 0
def execute (compare : DecidableLE ℝ) := NativeCappedMemoryForest.run q par D ε η 0 compare

theorem physical (compare : DecidableLE ℝ) : PhysicalBusiness.Sound
    (OriginalRows.graph E) q.source Copy.site (execute fees f eps η compare).book.physical :=
  (execute fees f eps η compare).sound

theorem history (compare : DecidableLE ℝ) : DirectReceipts.History (NativeCopiedReceipts.compiled (layout fees f eps η))
    (execute fees f eps η compare).book := (execute fees f eps η compare).history

theorem archive_work (compare : DecidableLE ℝ) :
    let out := execute fees f eps η compare
    out.activationChecks+out.serialChecks+out.writes≤(layout fees f eps η).jobs.length+out.opened.length+2*out.book.offers.length :=
  NativeCappedMemoryForest.archive_work q par D ε η 0 compare

theorem registered_rows :
    let l := layout fees f eps η
    (NativeCopiedRows.register (NativeRoles.operations E T (par).guard) l.placement l.permits).length≤16777216*q.packed.size := by
  intro l
  let ops := NativeRoles.operations E T (par).guard
  have total := NativeCopiedRows.register_count ops l.placement l.permits
  have rows : ops.length≤64*q.packed.size := NativeRoles.operations_size T (par).guard
  have lanes := NativeMountedMemorySlotBounds.doubled fees f eps
  calc
    _ ≤ ops.length*(2*K)*(2*K)*(2*K) := total
    _ ≤ (64*q.packed.size)*64*64*64 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul rows lanes) lanes) lanes
    _ = _ := by omega

variable (q) in
def run (limit : Nat) (compare : DecidableLE ℝ) :=
  execute (NativeMemoryGraft.prices q delta) (NativeGraftedClocks.run q limit delta) positive epsilon compare

end UndirectedSSSP.NativeMountedMemoryService
