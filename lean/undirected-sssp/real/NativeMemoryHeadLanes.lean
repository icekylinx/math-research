import NativeMemoryReadyLanes
import NativeGraftPhysicalEmitter

/-! A once-only writer can use the passive donor's independent lane.
The comparison in the registered row depends on the old address of each
endpoint, and the dispatch checks the independent sentinel launch. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryHeadLanes
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCopiedRows (Copy Registered)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryOperating (currentRow)
open NativeMemoryRegistration (raw micro)
open NativeMemoryCopies (old)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "L" => raw q p D δ ε slot
local notation "T" => NativeRoles.table (geometry q p)
local notation "ops" => NativeRoles.operations (HardeningPipeline.edges q.numerical) T p.guard
local notation "kept" => NativeCopiedRows.register ops (L).placement (L).permits

def retarget {n m k} {edges : NativeRoles.Edges n m} (r : Registered edges k) (t : Copy n k) : Registered edges k :=
  ⟨r.ordinal,r.op,r.fromSlot,t.slot,r.launchSlot⟩

theorem stored (r : currentRow q D) (member : r∈kept) (b : Handle q D) (role : b.role=r.op.head)
    (same : old b.slot=old r.toSlot) (on : (L).placement.live b=true) : retarget r b∈kept := by
  let v := retarget r b
  have head : v.head=b := by cases b with | mk z i => exact congrArg (fun a => Copy.mk a i) role.symm
  obtain ⟨number,tail,_,fit,tested⟩ := (NativeCopiedRows.register_exact ..).mp member
  apply (NativeCopiedRows.register_exact ..).mpr
  refine ⟨number,tail,head ▸ on,fit,?_⟩
  let F := NativeMemoryJobs.firstFibers q p D δ
  rw [NativeMemoryJobs.registered_price q p D δ ε (micro q) (NativeMemoryRegistration.micro_positive q) slot v]
  rw [NativeMemoryJobs.registered_price q p D δ ε (micro q) (NativeMemoryRegistration.micro_positive q) slot r] at tested
  change NativeOldRegistration.test _ _ (F.location (NativeOldRegistration.base r.op.head) (old b.slot))=true
  rw [same];exact tested

theorem callback {n m k} {edges : NativeRoles.Edges n m} {r : Registered edges k} (b : Copy n k) (P : NativeCopiedRows.Placement n k)
    (event : ProxyCalendar.Fire × PhysicalBusiness.Body (Copy n k)) (z : ℝ≥0) (used : NativeCopiedReceipts.Callback P r event z) :
    NativeCopiedReceipts.Callback P (retarget r b) event z := by
  cases used with
  | direct a dispatch on fire read => exact .direct a dispatch on fire read
  | terminal a dispatch on fire read => exact .terminal a dispatch on fire read

end UndirectedSSSP.NativeMemoryHeadLanes
