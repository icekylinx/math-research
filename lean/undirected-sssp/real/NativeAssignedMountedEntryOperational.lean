import NativeAssignedMountedExteriorMotion
import NativeAssignedMountedPassivePayments
import NativePreparedQuotedFirstReceipt
import NativeGraftPassivePrices

/-! Exterior payment is assembled uniformly in the physical forest.
The input-facing wrapper supplies the actual row, observation and budget. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace UndirectedSSSP.NativeAssignedMountedEntryOperational
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativeMemoryOperating (currentRow)
open NativeMemoryCopies (old)
open NativeOldRegistration (base)
open NativePreparedQuotedObservations (Seen)
open NativeCopiedBoundary (label)
open NativeGraftPassivePrices (delta epsilon)
open NativeMemoryRegistration (micro)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count) (guard : 1≤p.guard)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "cfg" => NativeAssignedQuotedConfiguration.configuration q p D delta seed inside delta.coe_nonneg guard epsilon (micro q) (NativeMemoryRegistration.micro_positive q)
local notation "L" => NativePreparedQuotedLayout.raw q p D (cfg)
local notation "ptr" => NativeAssignedMountedMotion.pointer q p D delta seed inside delta.coe_nonneg guard epsilon
local notation "kept" => NativeCopiedRows.register (NativeRoles.operations E T p.guard) (L).placement (L).permits
variable (routing : NativePreparedQuotedRouting.Family q p D ((NativeAssignedQuotedConfiguration.configuration q p D delta seed inside delta.coe_nonneg guard epsilon (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)))) (compare : DecidableLE ℝ)

include routing compare in
theorem paid (op : NativeRoles.Operation (HardeningPipeline.edges q.numerical)) (r : currentRow q D) (stored : r∈(NativeCopiedRows.register (NativeRoles.operations (HardeningPipeline.edges q.numerical) (NativeRoles.table (NativeGroupedSolve.geometry q p)) p.guard) (NativePreparedQuotedLayout.raw q p D (NativeAssignedQuotedConfiguration.configuration q p D delta seed inside delta.coe_nonneg guard epsilon (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q))).placement (NativePreparedQuotedLayout.raw q p D (NativeAssignedQuotedConfiguration.configuration q p D delta seed inside delta.coe_nonneg guard epsilon (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q))).permits))
    (kind : r.op=op) (a entry : Handle q D) (x : Seen q p D ((NativeAssignedQuotedConfiguration.configuration q p D delta seed inside delta.coe_nonneg guard epsilon (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q))) routing compare a)
    (endAt : r.head=entry) (alias_ : base a.role=base r.tail.role)
    (slot : old a.slot=old r.tail.slot) (late : NativeMemoryTargets.direction entry.role.role=some false)
    (here : a∈roster q p D) (ticket : entry∈roster q p D) (apart : a≠entry)
    (amount : ℝ) (height : (((NativeAssignedMountedMotion.pointer q p D delta seed inside delta.coe_nonneg guard epsilon)) a).position.container.height≤amount)
    (nonneg : 0≤max (NativeDelays.operation delta p.guard (NativeRoles.table (NativeGroupedSolve.geometry q p)) op).work amount)
    (room : x.record.1.key+max (NativeDelays.operation delta p.guard (NativeRoles.table (NativeGroupedSolve.geometry q p)) op).work amount≤
      NativeCopiedRows.adjust (NativeRoles.table (NativeGroupedSolve.geometry q p)) ((NativeAssignedQuotedConfiguration.configuration q p D delta seed inside delta.coe_nonneg guard epsilon (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q))).family.bottom entry (label q entry.site)) :
    NativePreparedQuotedFirstReceipt.Paid q p D ((NativeAssignedQuotedConfiguration.configuration q p D delta seed inside delta.coe_nonneg guard epsilon (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q))) routing compare x entry := by
  have direction : NativeMemoryTargets.direction r.head.role.role=some false := endAt.symm ▸ late
  have travel := NativeAssignedMountedExteriorMotion.actual q p D delta seed inside delta.coe_nonneg guard epsilon
    r stored a alias_ slot direction amount height
  rw [kind,endAt] at travel
  exact ⟨NativeAssignedMountedPassivePayments.separate q p D delta seed inside delta.coe_nonneg guard epsilon
    a entry here ticket apart,max (NativeDelays.operation delta p.guard (NativeRoles.table (NativeGroupedSolve.geometry q p)) op).work amount,nonneg,travel,room⟩


end UndirectedSSSP.NativeAssignedMountedEntryOperational
