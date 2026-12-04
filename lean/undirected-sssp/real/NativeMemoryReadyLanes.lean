import NativeMemoryOperating

/-! A once-only writer can use the passive donor's independent lane.
The comparison in the registered row depends on the old address of each
endpoint, and the dispatch checks the independent sentinel launch. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryReadyLanes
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
  ⟨r.ordinal,r.op,t.slot,r.toSlot,r.launchSlot⟩

theorem actual (r : currentRow q D) (stored : r∈kept) (ready : r.op.dispatch=.ready)
    (t : Handle q D) (named : t.role=r.op.tail) (same : old t.slot=old r.fromSlot) (live : (L).placement.live t=true) :
    retarget r t∈kept := by
  let v := retarget r t
  have tail : v.tail=t := by cases t with | mk z i => simpa only [v,retarget,Registered.tail,Copy.mk.injEq,and_true] using named.symm
  obtain ⟨number,_,head,_,first⟩ := (NativeCopiedRows.register_exact ..).mp stored
  apply (NativeCopiedRows.register_exact ..).mpr
  refine ⟨number,tail ▸ live,head,?_,?_⟩
  · simp only [retarget,Registered.launchFits,ready]
  · let F := NativeMemoryJobs.firstFibers q p D δ
    rw [NativeMemoryJobs.registered_price q p D δ ε (micro q) (NativeMemoryRegistration.micro_positive q) slot v]
    rw [NativeMemoryJobs.registered_price q p D δ ε (micro q) (NativeMemoryRegistration.micro_positive q) slot r] at first
    change NativeOldRegistration.test _ (F.location (NativeOldRegistration.base r.op.tail) (old t.slot)) _=true
    rw [same];exact first

end UndirectedSSSP.NativeMemoryReadyLanes
