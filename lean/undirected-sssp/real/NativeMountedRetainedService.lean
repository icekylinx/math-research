import NativeMountedMemoryService
import NativeRetainedQuotedAgenda

/-! Run the retained physical heap on the normalized copy-aware ordinary
forest. Completed raw adjacency scans spend original numbered rows, and
each retirement consumes one location of the bounded doubled inventory. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedRetainedService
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

variable (η : ℝ)
local notation "layout" => NativeMemoryRegistration.raw q par D ε η 0
local notation "route" => NativeQuotedRouting.canonical q par D ε η 0
local notation "exec" => NativeRetainedQuotedAgenda.run q par D ε η 0 route

def run (compare : DecidableLE ℝ) := exec compare

theorem row_work (compare : DecidableLE ℝ) :
    (run fees f eps η compare).carry.rowWrites≤16777216*q.packed.size :=
  (NativeRetainedQuotedAgenda.row_bound q par D ε η 0 route compare).trans
    (NativeMountedMemoryService.registered_rows fees f eps η)

theorem popped (compare : DecidableLE ℝ) : (run fees f eps η compare).carry.pops≤512*q.addresses.size := by
  have stock := (NativeRetainedQuotedAgenda.retirement_stock q par D ε η 0 route compare).1
  have seats := NativeMountedMemorySlotBounds.doubled fees f eps
  calc _ ≤ 8*q.addresses.size*(2*K) := stock
       _ ≤ 8*q.addresses.size*64 := Nat.mul_le_mul_left _ seats
       _ = _ := by omega

theorem chronology (compare : DecidableLE ℝ) :
    let out := run fees f eps η compare
    let canonical := NativeQuotedForestAgenda.run q par D ε η 0 route compare
    out.opened=canonical.opened ∧ out.book=canonical.book ∧
      NativeSoftBodyPending.volume out.carry.inbox+out.carry.drained≤out.carry.arrivals := by
  have eq := NativeRetainedQuotedAgenda.actual q par D ε η 0 route compare
  exact ⟨eq.1,eq.2.1,eq.2.2.2⟩

end UndirectedSSSP.NativeMountedRetainedService
