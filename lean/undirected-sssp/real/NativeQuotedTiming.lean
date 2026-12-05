import NativeQuotedRouting
import NativeQuotedObservations
import NativeCappedMemoryChronology
import NativeRetimeCutTransfer
import NativeQuotedRootCalendar

/-! Correctness with independently prepared certified root itineraries.

 A genuine earlier addressed offer bounds its observed body-aware
receiver at the current root, including equal-clock sibling cuts. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1700000
namespace UndirectedSSSP.NativeQuotedTiming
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
variable (routing : NativeQuotedRouting.Family q p D δ ε slot)
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "rows" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

local notation "program" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
local notation "task" => NativeCappedMemoryForest.task q p D δ ε slot

local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement

open NativeQuotedForestEntries (Entry)
open NativeQuotedForestAgenda (run spec)
local notation "E" => Entry q p D δ ε slot routing
open ProxyCalendar.ObservedForest (Nonnegative barrier)
open NativeSchedule (Positioned)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {q p D δ ε slot routing}

private abbrev execution (e : E) :=
  (NativeQuotedMemoryService.execute q p D δ ε slot (routing e.job e.listed) e.job e.listed e.before).1
private abbrev payment (e : E) := NativeQuotedMemoryService.payment q p D δ ε slot (routing e.job e.listed) e.job e.listed
private abbrev task_ (e : E) := NativeQuotedRootCalendar.job q p D δ ε slot (routing e.job e.listed) e.job e.listed

private theorem projected (e : E) (x : Sample H H e.job.original.tree) (hx : x∈e.samples) :
    x∈(NativeRetimeProjection.state (payment e) (execution e)).samples := by
  change x∈e.state.samples at hx
  rw [e.executed] at hx
  exact hx

private theorem placed (e : E) :
    ∀x∈(execution e).samples,Positioned ((task_ e).opening e.before) ((task_ e).cap e.before) x.reading := by
  intro x mem
  have span := NativeQuotedRootCalendar.cuts q p D δ ε slot (routing e.job e.listed) e.job e.listed e.before
  obtain ⟨adds,eq,each,_⟩ := span.pieces
  rw [List.append_nil] at eq
  have found : x∈adds := eq ▸ mem
  obtain ⟨read,where_,same⟩ := each x found
  rw [same]
  exact where_

private theorem ordered (e : E) : NativeCappedScalarOrder.Order (execution e).samples := by
  have span := NativeQuotedRootCalendar.cuts q p D δ ε slot (routing e.job e.listed) e.job e.listed e.before
  have records := NativeQuotedRootRecords.records q p D δ ε slot (routing e.job e.listed) e.job e.listed e.before e.sound
  apply NativeCappedCutSpans.order _ _ span
  simpa [NativeSoftBodyArchive.events,NativeColdPhysical.physical,List.pairwise_reverse,List.pairwise_map] using records.1.serial.sorted

private theorem nn {t : MarkTree.Tree ℝ} (positive : CompleteNativeGrid.PositiveWidths t) : Nonnegative t := by
  induction t with
  | vertex => trivial
  | join l w r il ir => exact ⟨positive.1.le,il positive.2.1,ir positive.2.2⟩

theorem earlier (e : E) (x y : Sample H H e.job.original.tree) (rx : x∈e.samples) (ry : y∈e.samples)
    (target : MarkTree.Site e.job.original.tree) (apart : x.reading.address≠target) (price : ℝ)
    (paid : x.reading.event.key+barrier x.reading.address target≤price) (due : (y.reading.cut target).Admits price) :
    x.reading.event.serial<y.reading.event.serial :=
  NativeRetimeCutTransfer.earlier (payment e) (execution e) _ _ (placed e) (ordered e)
    (projected e x rx) (projected e y ry) target apart price paid due

theorem own (e : E) (x : Sample H H e.job.original.tree) (hx : x∈e.samples) :
    (x.reading.cut x.reading.address).Admits x.reading.event.key := by
  obtain ⟨y,hy,rfl⟩ := (NativeRetimeProjection.member (payment e) (execution e) x).mp (projected e x hx)
  change (y.reading.cut (NativeRetimePayment.forward _ (NativeRetimePayment.backward _ y.reading.address))).Admits y.reading.event.key
  rw [NativeRetimePayment.onto]
  exact NativeCappedScalarOrder.own _ (placed e y hy)

theorem gate (e : E) (x : Sample H H e.job.original.tree) (hx : x∈e.samples) (i : H) (price : ℝ≥0)
    (due : e.job.original.location.ports.ticketRoot i<e.job.original.location.ports.root ∨
      e.job.original.location.ports.ticketRoot i=e.job.original.location.ports.root ∧
        e.job.original.location.ports.adjust i price+barrier
          (e.job.original.location.address (e.job.original.location.ports.ticket i)) x.reading.address≤x.reading.event.key) :
    NativePassiveReceipts.admits e.job.original.location x i price :=
  NativeRetimeCutTransfer.gate (payment e) (execution e) _ _ (placed e) e.job.original.location (projected e x hx) i price due

theorem predecessor (e : E) (x : Sample H H e.job.original.tree) (hx : x∈e.samples) {a b : H} {pa pb : ℝ≥0}
    (paid : e.job.original.location.ports.ticketRoot a<e.job.original.location.ports.ticketRoot b ∨
      e.job.original.location.ports.ticketRoot a=e.job.original.location.ports.ticketRoot b ∧
        e.job.original.location.ports.adjust a pa+barrier
          (e.job.original.location.address (e.job.original.location.ports.ticket a))
          (e.job.original.location.address (e.job.original.location.ports.ticket b))≤e.job.original.location.ports.adjust b pb)
    (due : NativePassiveReceipts.admits e.job.original.location x b pb) :
    NativePassiveReceipts.admits e.job.original.location x a pa := by
  obtain ⟨y,hy,rfl⟩ := (NativeRetimeProjection.member (payment e) (execution e) x).mp (projected e x hx)
  apply NativePhysicalCalendar.gate_predecessor (NativeQuotedMemoryService.location q p D δ ε slot (routing e.job e.listed) e.job e.listed)
    (nn (NativeQuotedMemoryService.widths q p D δ ε slot (routing e.job e.listed) e.job e.listed)) (placed e y hy) ?_ due
  apply paid.imp_right
  rintro ⟨same,bound⟩
  exact ⟨same,(add_le_add_right (NativeRetimeProjection.barrier_le (payment e) _ _) _).trans bound⟩

theorem deadline (e : E) {past ideal y : Sample H H e.job.original.tree} (sent : past∈e.samples) (used : ideal∈e.samples)
    (seen : y∈e.samples) (prior : past.reading.event.serial≤ideal.reading.event.serial) (apart : ideal.reading.address≠y.reading.address)
    (target : ProxyCalendar.Fire) (home : target.root=e.job.original.location.ports.root) (dest : target.address=y.reading.event.address)
    (price limit : ℝ) (value : price≤limit) (paid : ideal.reading.event.key+barrier ideal.reading.address y.reading.address≤limit)
    (stored : ProxyCalendar.emit past.reading.event target price (fun _ => past.reading.cut y.reading.address)∈e.after.offers) :
    y.reading.event.key≤limit := by
  apply NativeRetimeCutTransfer.deadline (payment e) (execution e) _ _ (placed e) (ordered e)
    (nn (NativeQuotedMemoryService.widths q p D δ ε slot (routing e.job e.listed) e.job e.listed))
    (projected e past sent) (projected e ideal used) (projected e y seen) prior apart target price limit value paid
  intro offer early
  obtain ⟨z,hz,eq⟩ := (NativeRetimeProjection.member (payment e) (execution e) y).mp (projected e y seen)
  have timely := NativeQuotedRootCalendar.timely q p D δ ε slot (routing e.job e.listed) e.job e.listed e.before
  have present : offer∈(execution e).store.machine.body.offers := by
    change offer∈e.state.store.machine.body.offers at stored
    rw [e.executed] at stored
    exact stored
  have address : offer.destination=z.reading.event.address := by
    change target.address=z.reading.event.address
    rw [←eq] at dest
    exact dest
  have time : offer.sentAt<z.reading.event.serial := by rw [←eq] at early;exact early
  have bound := timely.received_bound z hz offer present time home address
  rw [←eq]
  exact bound

end UndirectedSSSP.NativeQuotedTiming
