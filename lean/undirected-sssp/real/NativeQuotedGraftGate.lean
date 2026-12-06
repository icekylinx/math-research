import NativeQuotedRouting
import NativeQuotedPayments
import NativeQuotedPrices
import NativeQuotedTiming
/-! Correctness with independently prepared certified root itineraries.

 Lower keys and sufficient passive deadlines for the archived actual
capped callback at a named copied handle. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeQuotedGraftGate
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativeMemoryRegistration (raw micro)
open NativeQuotedForestEntries (Entry)
open NativeCopiedAdmission (jobs)
open NativeCopiedBoundary (label)
open NativePassiveReceipts (admits)
open NativePhysicalCalendar (Sample)
open NativeSchedule (Positioned)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
variable (routing : NativeQuotedRouting.Family q p D δ ε slot)
local notation "L" => raw q p D δ ε slot
local notation "G" => geometry q p
local notation "H" => Handle q D
local notation "E" => Entry q p D δ ε slot routing
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "point" => NativeMemoryJobs.clock q p D δ ε (micro q)
local notation "code_" => NativeMemoryPhysicalProgram.compile q p D δ ε slot

variable (compare : DecidableLE ℝ)
local notation "O" => NativeQuotedObservations.Seen q p D δ ε slot routing compare

theorem lower (a : H) (x : O a) :
    (NativeRoles.baselines G (label q) (NativeCopiedBoundary.metric q)).baseline a.role.index.val≤x.record.1.key := by
  have bound := NativeQuotedPrices.Seen.lower (label q) (NativeCopiedBoundary.metric q) x
  change (NativeCopiedRows.baselines G (label q) (NativeCopiedBoundary.metric q) (2*capacity q D)).baseline x.record.1.address≤x.record.1.key at bound
  rw [x.address,NativeCopiedRows.baseline_eq] at bound
  exact bound

theorem admits_at {a : H} (x : O a) (t : H) (value : ℝ≥0) (fee : ℝ) (nn : 0≤fee)
    (same : (point t).tree=(point a).tree) (clock : NativeOldRegistration.test fee (point t) (point a)=true)
    (paid : NativeCopiedRows.adjust T (NativeMemoryCopies.bottom M) t value+fee≤x.record.1.key) :
    admits x.root.job.original.location x.sample t value := by
  have atT : (point t).tree=x.root.job.original.id := same.trans x.home.symm
  have bound := NativeCappedMemoryScalarFlow.paid_at q p D δ ε slot x.root.job x.root.listed t a atT x.home.symm fee nn clock
  have address := NativeColdMount.inverse q p D δ ε slot x.root.job x.root.listed x.sample.reading.address a
    (x.logged.assigned.trans (congrArg some x.handle))
  apply NativeQuotedTiming.gate x.root x.sample x.archived t value
  right
  refine ⟨(NativeQuotedPayments.home q p D δ ε slot routing x.root t).trans atT,?_⟩
  rw [NativeQuotedPayments.ticket,NativeQuotedPayments.price,←address]
  exact (add_le_add_right bound _).trans paid

end UndirectedSSSP.NativeQuotedGraftGate
