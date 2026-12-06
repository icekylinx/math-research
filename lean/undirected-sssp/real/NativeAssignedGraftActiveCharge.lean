import NativeAssignedGraftChoice
import NativeAssignedMountedOperational
import NativeAssignedMountedAliasMotion
import NativeAssignedMountedProxyCharge
import NativeAssignedMountedActiveShort
import NativeGraftActiveCharge

/-! The actual configured active edge pays both promoted endpoints and
any observer sharing the selected launcher's container. -/
noncomputable section
set_option maxHeartbeats 3300000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedGraftActiveCharge
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeCopiedReadyRows (Scope proxy)
open NativeBodyMemory (radius native)
open NativeMemoryJobs (Handle capacity roster scope)
open NativeMemoryCopies (old read)
open NativeMemoryOperating (currentRow)
open NativeMemoryRegistration (raw micro)
open NativeOldRegistration (base test)
open MemoryBands (Band advance)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "N" => q.addresses.size
local notation "D" => NativeAssignedGraftChoice.forest q limit
local notation "cfg" => NativeAssignedGraftChoice.configuration q limit
local notation "inside" => NativeAssignedMountedRows.mounted_root (NativeMemoryGraft.prices q delta) (NativeGraftedClocks.run q limit delta) positive
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok N
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "L" => NativeAssignedGraftChoice.layout q limit
local notation "clock" => (cfg).family.clock
local notation "kept" => NativeCopiedRows.register (NativeRoles.operations E T (P).guard) (L).placement (L).permits

def fee (w a b : ℝ) := max ((w+a+b)/786432) (max (2*a/65536) (2*b/65536))

theorem working (r : currentRow q D) (stored : r∈kept) (a : Handle q D)
    (fromReceipt : r.tail.role.role=.receipt) (slots : old r.launchSlot=old r.fromSlot)
    (launcher : proxy r∈roster q P D) (here : Scope T (L).placement a r)
    (j : Fin (G).bodyCount) (ox : (G).owner.get r.tail.site=some j) (oy : (G).owner.get r.head.site=some j) :
    NativeAssignedMountedOperational.Paid q P D 0 (inside) (guard) fee r a :=
  NativeAssignedMountedOperational.working q P D 0 (inside) (guard) fee (fun _ _ _ => rfl)
    r stored a fromReceipt slots launcher here j ox oy

theorem short_fee {w x y bottom : ℝ} (short : w≤4*max x y) (drop : 2*x≤bottom)
    (window : y<2*bottom) (pos : 0≤bottom) : fee w x y≤bottom/16 := by
  unfold fee
  rcases le_total x y with h|h <;> simp only [max_eq_right h,max_eq_left h] at short
  all_goals exact max_le (by linarith) (max_le (by linarith) (by linarith))

end UndirectedSSSP.NativeAssignedGraftActiveCharge
