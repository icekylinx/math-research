import NativeCappedCutExecution
import NativeCappedMemoryDeadlines
import NativeCappedFootprint

/-! Pairwise tagged cut chronology and literal scalar delivery on the
concrete compiled twice-relocated memory root. The caller supplies the
actual selected offer and the indicated physical path charge. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedMemoryChronology
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeCappedCutSpans (Span Window)
open NativePhysicalCalendar (Sample)
open PhysicalBusiness (Sound)
open NativeCopiedRows (Copy)
open ProxyCalendar.ObservedForest (Nonnegative barrier)
open NativeCuts (Cut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "roads" => NativeMemoryPhysicalRoutes.roads q p D
local notation "code_" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
local notation "task" => fun reserve (j : J) (listed : j∈(L).jobs) =>
  (NativeClockMemory.attach q p D reserve (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) j
    (NativeClockMemory.positive q p D δ ε slot j listed)).original
local notation "out" => fun (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) =>
  (NativeMemoryPhysicalProgram.execute q p D δ ε slot j listed (code_ j listed) book).1

theorem spans (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) :
    let job := (task) (code_ j listed).geometry.reserve j listed
    Span (Window ⟨id,id⟩ (job.opening book) (job.cap book)) [] ((out) j listed book).samples := by
  intro job
  let c := code_ j listed
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  have made := NativeMemoryPhysicalProgram.compiled q p D δ ε slot j listed
  obtain ⟨p_,good,⟨shape⟩⟩ := NativeMemoryPhysicalPlan.prepared q p D δ ε slot j listed
  obtain rfl := Option.some.inj (made.symm.trans good)
  have positive := NativePhysicalReserveTable.nonnegative roads j.original.tree j.original.location.handle
  have layout := NativeCappedMemoryLayout.actual q p D δ ε slot c.geometry.spare roads c.geometry.reserve positive j listed c.code made
  exact NativeCappedCutExecution.begun slots c.code.leaders j.original.location (NativeCopiedReceipts.compiled L) _ c.code.program
    shape layout (job.opening book) (job.cap book) (NativeColdPhysical.mount slots (job.initial book))

theorem order (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H)
    (sound : Sound G q.source Copy.site book.physical) : NativeCappedScalarOrder.Order ((out) j listed book).samples := by
  have law := (NativeMemoryPhysicalProgram.samples q p D δ ε slot j listed book sound).1
  apply NativeCappedCutSpans.order _ _ (spans q p D δ ε slot j listed book)
  simpa [NativeColdArchive.events,NativeColdPhysical.physical,List.pairwise_reverse,List.pairwise_map] using law.serial.sorted

private theorem nn {t : MarkTree.Tree ℝ} (positive : CompleteNativeGrid.PositiveWidths t) : Nonnegative t := by
  induction t with
  | vertex => trivial
  | join l w r il ir => exact ⟨positive.1.le,il positive.2.1,ir positive.2.2⟩

theorem deadline (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H)
    (sound : Sound G q.source Copy.site book.physical)
    {past ideal y : Sample H H j.original.tree} (sent : past∈((out) j listed book).samples)
    (used : ideal∈((out) j listed book).samples) (seen : y∈((out) j listed book).samples)
    (prior : past.reading.event.serial≤ideal.reading.event.serial) (apart : ideal.reading.address≠y.reading.address)
    (target : ProxyCalendar.Fire) (home : target.root=j.original.location.ports.root) (dest : target.address=y.reading.event.address)
    (price limit : ℝ) (value : price≤limit) (paid : ideal.reading.event.key+barrier ideal.reading.address y.reading.address≤limit)
    (stored : ProxyCalendar.emit past.reading.event target price (fun _ => past.reading.cut y.reading.address)∈
      ((out) j listed book).store.machine.body.offers) : y.reading.event.key≤limit := by
  let c := code_ j listed
  have placed := NativeCappedFootprint.actual q p D δ ε slot j listed c.geometry.reserve book c.code
  apply NativeCappedScalarOrder.deadline _ (order q p D δ ε slot j listed book sound) _ _ placed
    (nn (NativeClockMemory.positive q p D δ ε slot j listed)) sent used seen prior apart target price limit value paid
  exact fun before => NativeCappedMemoryDeadlines.received_bound q p D δ ε slot j listed book y seen _ stored before home dest

theorem writer_before (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H)
    (sound : Sound G q.source Copy.site book.physical) {sender receiver : Sample H H j.original.tree}
    (sent : sender∈((out) j listed book).samples) (seen : receiver∈((out) j listed book).samples)
    (dest : MarkTree.Site j.original.tree) (apart : sender.reading.address≠dest) (price : ℝ)
    (paid : sender.reading.event.key+barrier sender.reading.address dest≤price) (due : (receiver.reading.cut dest).Admits price) :
    sender.reading.event.serial<receiver.reading.event.serial :=
  NativeCappedScalarOrder.writer_before _ (order q p D δ ε slot j listed book sound) _ _
    (NativeCappedFootprint.actual q p D δ ε slot j listed (code_ j listed).geometry.reserve book (code_ j listed).code)
    sent seen dest apart price paid due

end UndirectedSSSP.NativeCappedMemoryChronology
