import NativeGraftSource
import NativeMemorySamplePayments

/-! Turn a paid physical pointer into admission by the tagged cut of an
actual observed callback. The archived reading supplies its own cut and key. -/
noncomputable section
set_option maxHeartbeats 1700000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryActualCuts
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryProgram (program)
open NativeCopiedAdmission (Seen jobs native)
open NativeCopiedReceipts (compiled)
open NativeOldRegistration (test)
open NativePhysicalCalendar (Sample)
open NativeRootForest (Executed)
open NativePassiveReceipts (admits)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "L" => program q p D δ ε slot
local notation "point" => NativeMemoryJobs.clock q p D δ ε (NativeMemoryRegistration.micro q)
local notation "T" => NativeRoles.table (geometry q p)
local notation "M" => NativeBodyMemory.fromGeometry (geometry q p)

theorem positioned (r : Executed (Handle q D) (Handle q D)) (opened : r∈(native L).opened)
    (o : Sample (Handle q D) (Handle q D) r.job.tree) (used : o∈r.samples) :
    NativeSchedule.Positioned (r.job.opening r.before) (r.job.cap r.before) o.reading := by
  apply NativePassiveReceipts.job_sample_positioned r.job (compiled L) r.before
  change o∈r.result.1.samples at used
  rwa [NativeEntryRelease.executed_result (compiled L) (L).seeds (jobs L) (GraphForest.initial (L).source) r opened] at used

theorem admits_at {a : Handle q D} (x : Seen L a) (t : Handle q D) (value : ℝ≥0) (fee : ℝ) (positive : 0≤fee)
    (same : (point t).tree=(point a).tree)
    (paid : test fee (point t) (point a)=true) (inTime : NativeCopiedRows.adjust T (NativeMemoryCopies.bottom M) t value+fee≤x.record.1.key) :
    admits x.root.job.location x.sample t value := by
  let job := x.root.job
  have mem : job∈jobs L := (NativeRootForest.entered (compiled L) (L).seeds (jobs L) (GraphForest.initial (L).source) x.root x.opened).1
  have atA : (point a).tree=job.id := x.home.symm
  have atT := same.trans atA
  have cap := NativeMemoryProgram.paid_at q p D δ ε slot job mem t a atT atA fee positive paid
  have actual := (NativeMemoryProgram.routing q p D δ ε slot).inverse job mem x.sample.reading.address a
    (x.logged.assigned.trans (congrArg some x.handle))
  apply NativePhysicalCalendar.gate_deadline job.location (positioned q p D δ ε slot x.root x.opened x.sample x.archived)
  right
  refine ⟨((NativeMemoryProgram.ports q p D δ ε slot).home job mem t).trans atT,?_⟩
  rw [NativeMemorySamplePayments.raw_port q p D δ ε slot job mem,NativeMemorySamplePayments.price q p D δ ε slot job mem,←actual]
  exact (add_le_add_right cap _).trans inTime

end UndirectedSSSP.NativeMemoryActualCuts
