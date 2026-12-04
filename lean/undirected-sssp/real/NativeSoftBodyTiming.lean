import NativeSoftBodyObservations
import NativeCappedMemoryChronology

/-! A genuine earlier addressed offer bounds its observed body-aware
receiver at the current root, including equal-clock sibling cuts. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1700000
namespace UndirectedSSSP.NativeSoftBodyTiming
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativePhysicalCalendar (Sample)
open NativeCappedShape (Own)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
open NativeSoftBodyMemory (owner bank visitor begin)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "rows" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

local notation "program" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
local notation "task" => NativeCappedMemoryForest.task q p D δ ε slot

local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement

open NativeSoftBodyEntries (Entry)
open NativeSoftBodyIndexedRoots (run spec)
local notation "E" => Entry q p D δ ε slot
open ProxyCalendar.ObservedForest (Nonnegative barrier)
open NativeSchedule (Positioned)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {q p D δ ε slot}

theorem placed (e : E) :
    let job := task e.job e.listed (program e.job e.listed).geometry.reserve
    ∀x∈e.samples,Positioned (job.opening e.before) (job.cap e.before) x.reading := by
  intro job x mem
  have span := NativeSoftBodyCalendar.cuts q p D δ ε slot e.job e.listed e.before
  rw [←e.executed] at span
  obtain ⟨adds,eq,each,_⟩ := span.pieces
  rw [List.append_nil] at eq
  have found : x∈adds := eq ▸ mem
  obtain ⟨read,where_,same⟩ := each x found
  rw [same];exact where_

theorem ordered (e : E) : NativeCappedScalarOrder.Order e.samples := by
  have span := NativeSoftBodyCalendar.cuts q p D δ ε slot e.job e.listed e.before
  rw [←e.executed] at span
  apply NativeCappedCutSpans.order _ _ span
  simpa [NativeSoftBodyArchive.events,NativeColdPhysical.physical,List.pairwise_reverse,List.pairwise_map] using e.records.1.serial.sorted

theorem earlier (e : E) (x y : Sample H H e.job.original.tree) (rx : x∈e.samples) (ry : y∈e.samples)
    (target : MarkTree.Site e.job.original.tree) (apart : x.reading.address≠target) (price : ℝ)
    (paid : x.reading.event.key+barrier x.reading.address target≤price) (due : (y.reading.cut target).Admits price) :
    x.reading.event.serial<y.reading.event.serial :=
  NativeCappedScalarOrder.writer_before _ (ordered e) _ _ (placed e) rx ry target apart price paid due

private theorem nn {t : MarkTree.Tree ℝ} (positive : CompleteNativeGrid.PositiveWidths t) : Nonnegative t := by
  induction t with
  | vertex => trivial
  | join l w r il ir => exact ⟨positive.1.le,il positive.2.1,ir positive.2.2⟩

theorem deadline (e : E) {past ideal y : Sample H H e.job.original.tree} (sent : past∈e.samples) (used : ideal∈e.samples)
    (seen : y∈e.samples) (prior : past.reading.event.serial≤ideal.reading.event.serial) (apart : ideal.reading.address≠y.reading.address)
    (target : ProxyCalendar.Fire) (home : target.root=e.job.original.location.ports.root) (dest : target.address=y.reading.event.address)
    (price limit : ℝ) (value : price≤limit) (paid : ideal.reading.event.key+barrier ideal.reading.address y.reading.address≤limit)
    (stored : ProxyCalendar.emit past.reading.event target price (fun _ => past.reading.cut y.reading.address)∈e.after.offers) :
    y.reading.event.key≤limit := by
  apply NativeCappedScalarOrder.deadline _ (ordered e) _ _ (placed e)
    (nn (NativeClockMemory.positive q p D δ ε slot e.job e.listed)) sent used seen prior apart target price limit value paid
  have timely := NativeSoftBodyCalendar.timely q p D δ ε slot e.job e.listed e.before
  rw [←e.executed] at timely
  exact fun lt => timely.received_bound y seen _ stored lt home dest

end UndirectedSSSP.NativeSoftBodyTiming
