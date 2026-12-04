import NativeCappedMemoryEffects

/-! Real capped scalar and exterior bank effects, using the emitted row
and observed destination from the compiled root's own callback archive. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedMemoryDelivery
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeCappedCutSpans (Span Window)
open NativePhysicalCalendar (Sample)
open PhysicalBusiness (Sound)
open NativeCopiedRows (Copy)
open ProxyCalendar.ObservedForest (barrier)
open NativeCuts (Cut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "rows" => NativeCopiedReceipts.compiled L
local notation "code_" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
local notation "out" => fun (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) =>
  (NativeMemoryPhysicalProgram.execute q p D δ ε slot j listed (code_ j listed) book).1

theorem scalar (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H)
    (sound : Sound G q.source Copy.site book.physical) (history : DirectReceipts.History rows book)
    {past ideal y : Sample H H j.original.tree} (sent : past∈((out) j listed book).samples)
    (used : ideal∈((out) j listed book).samples) (seen : y∈((out) j listed book).samples)
    (prior : past.reading.event.serial≤ideal.reading.event.serial) (apart : ideal.reading.address≠y.reading.address)
    (batch : PhysicalBusiness.Batch G Copy.site) (stored : batch∈(rows).batches) (z : ℝ≥0)
    (read : ExteriorWrites.FixedSource batch past.reading.event past.snapshot z)
    (row : PhysicalBusiness.Row G Copy.site batch.ticket) (installed : row∈batch.rows)
    (target : ProxyCalendar.Fire) (home : target.root=j.original.location.ports.root) (dest : target.address=y.reading.event.address)
    (price limit : ℝ) (intended : RegisteredReceivers.intended z row=some (target,price))
    (value : price≤limit) (paid : ideal.reading.event.key+barrier ideal.reading.address y.reading.address≤limit) :
    y.reading.event.key≤limit := by
  have law := (NativeMemoryPhysicalProgram.samples q p D δ ε slot j listed book sound).1
  have logged := law.logged y seen
  have equality : (j.original.location.ports.template y.handle).address=target.address := by
    rw [dest];exact (congrArg ProxyCalendar.Fire.address logged.template).symm
  have reg := NativeCappedStart.registered q p D δ ε slot j listed
  have actual := (NativeCappedMemoryEffects.actual q p D δ ε slot j listed book history).issued
    past sent batch stored z read row installed target price intended
  have address : j.original.location.address (j.original.location.ports.destination target)=y.reading.address := by
    have pointer := NativeColdMount.inverse q p D δ ε slot j listed y.reading.address y.handle logged.assigned
    have toTarget : NativePrices.destination row=some target := by
      cases row <;> simp_all [RegisteredReceivers.intended,NativePrices.destination]
    have indexed := reg batch stored row installed target toTarget home
    have same := indexed.trans equality.symm
    rw [(L).templates j listed _,(L).templates j listed _] at same
    have handle := NativeCopiedRows.Copy.index_injective (Fin.ext same)
    rw [handle];exact pointer
  rw [address] at actual
  exact NativeCappedMemoryChronology.deadline q p D δ ε slot j listed book sound sent used seen prior apart target home dest price limit value paid actual

theorem exterior (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H)
    (sound : Sound G q.source Copy.site book.physical) (history : DirectReceipts.History rows book)
    {sender receiver : Sample H H j.original.tree} (sent : sender∈((out) j listed book).samples) (seen : receiver∈((out) j listed book).samples)
    (t : H) (z : ℝ≥0) (write : DirectReceipts.Written rows (sender.reading.event,sender.snapshot) t .receipt z)
    (dest : MarkTree.Site j.original.tree) (apart : sender.reading.address≠dest) (price : ℝ)
    (paid : sender.reading.event.key+barrier sender.reading.address dest≤price) (due : (receiver.reading.cut dest).Admits price) :
    RawRetirement.Covers (receiver.before.bank.raw t) z := by
  have prior := NativeCappedMemoryChronology.writer_before q p D δ ε slot j listed book sound sent seen dest apart price paid due
  have record := ((NativeMemoryPhysicalProgram.samples q p D δ ε slot j listed book sound).1.logged sender sent).sample
  exact (NativeCappedMemoryEffects.actual q p D δ ε slot j listed book history).reads.2.2 receiver seen _ record prior t z write

end UndirectedSSSP.NativeCappedMemoryDelivery
