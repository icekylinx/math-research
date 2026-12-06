import NativeSoftBodyTiming

/-! Real capped scalar and exterior bank effects, using the emitted row
and observed destination from the compiled root's own callback archive. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeSoftBodyDelivery
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeSoftBodyEntries (Entry)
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
local notation "E" => Entry q p D δ ε slot
theorem scalar (e : E)
    {past ideal y : Sample H H e.job.original.tree} (sent : past∈e.samples)
    (used : ideal∈e.samples) (seen : y∈e.samples)
    (prior : past.reading.event.serial≤ideal.reading.event.serial) (apart : ideal.reading.address≠y.reading.address)
    (batch : PhysicalBusiness.Batch G Copy.site) (stored : batch∈(rows).batches) (z : ℝ≥0)
    (read : ExteriorWrites.FixedSource batch past.reading.event past.snapshot z)
    (row : PhysicalBusiness.Row G Copy.site batch.ticket) (installed : row∈batch.rows)
    (target : ProxyCalendar.Fire) (home : target.root=e.job.original.location.ports.root) (dest : target.address=y.reading.event.address)
    (price limit : ℝ) (intended : RegisteredReceivers.intended z row=some (target,price))
    (value : price≤limit) (paid : ideal.reading.event.key+barrier ideal.reading.address y.reading.address≤limit) :
    y.reading.event.key≤limit := by
  have law := e.records.1
  have logged := law.logged y seen
  have equality : (e.job.original.location.ports.template y.handle).address=target.address := by
    rw [dest];exact (congrArg ProxyCalendar.Fire.address logged.template).symm
  have reg := NativeCappedStart.registered q p D δ ε slot e.job e.listed
  have actual := e.effects.issued
    past sent batch stored z read row installed target price intended
  have address : e.job.original.location.address (e.job.original.location.ports.destination target)=y.reading.address := by
    have pointer := NativeColdMount.inverse q p D δ ε slot e.job e.listed y.reading.address y.handle logged.assigned
    have toTarget : NativePrices.destination row=some target := by
      cases row <;> simp_all [RegisteredReceivers.intended,NativePrices.destination]
    have indexed := reg batch stored row installed target toTarget home
    have same := indexed.trans equality.symm
    rw [(L).templates e.job e.listed _,(L).templates e.job e.listed _] at same
    have handle := NativeCopiedRows.Copy.index_injective (Fin.ext same)
    rw [handle];exact pointer
  rw [address] at actual
  exact NativeSoftBodyTiming.deadline e sent used seen prior apart target home dest price limit value paid actual

theorem exterior (e : E)
    {sender receiver : Sample H H e.job.original.tree} (sent : sender∈e.samples) (seen : receiver∈e.samples)
    (t : H) (z : ℝ≥0) (write : DirectReceipts.Written rows (sender.reading.event,sender.snapshot) t .receipt z)
    (dest : MarkTree.Site e.job.original.tree) (apart : sender.reading.address≠dest) (price : ℝ)
    (paid : sender.reading.event.key+barrier sender.reading.address dest≤price) (due : (receiver.reading.cut dest).Admits price) :
    RawRetirement.Covers (receiver.before.bank.raw t) z := by
  have prior := NativeSoftBodyTiming.earlier e sender receiver sent seen dest apart price paid due
  have record := (e.records.1.logged sender sent).sample
  exact e.effects.reads.2.2 receiver seen _ record prior t z write

end UndirectedSSSP.NativeSoftBodyDelivery
