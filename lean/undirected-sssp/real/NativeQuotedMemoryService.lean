import NativeAdjacentPhysicalPlan
import NativeSoftBodyMemory
/-! Explicit per-job certified route quotes.

 The cap-exhausting physical service on the two final placements.
Its compiled code uses normalized units, the original numbered
callback roster and the observer-selected soft-body business. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1700000
namespace UndirectedSSSP.NativeQuotedMemoryService
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest capacity Handle)
open NativeRetimePayment (forward backward)
open NativeCappedForest (ClockTree)
open NativePhysicalCalendar (Addressing)
open MarkTree (Site)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
variable (quoted : ∀a b : Handle q D, NativeCertificateRouter.Quote
  (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D) a b)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "pts" => NativeCappedMemory.anchors q p D
local notation "quote" => (fun a b => (quoted a b).amount)
local notation "roads" => (fun a b => (quoted a b).leg)
local notation "priced" => (fun a b => NativeCertificateRouter.Quote.priced (quoted a b))
local notation "step" => NativeMemoryRegistration.micro q

theorem hierarchy (j : J) (listed : j∈(L).jobs) : OrderedCuts.Hierarchy j.original.tree := by
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,live,rfl⟩ := (NativeFiberJobs.shape ..).mp hit
  exact (NativeMemoryJobs.frames q p D δ ε (step) i.val).ordered
    (NativeLaneAnchors.ordered _ _ ((NativeMemoryJobs.first q p D δ i.val).ordered (D.shapes i)))

variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count) (listed : j∈(NativeMemoryRegistration.raw q p D δ ε slot).jobs)
local notation "w" => NativeClockMemory.positive q p D δ ε slot j listed
local notation "named" => j.original.location.handle
local notation "metric" => NativeAdjacentRetime.metric (quote) j.original.tree (w) (named)
local notation "oldSlots" => NativeColdMount.slots q p D δ ε slot j listed
local notation "reserve" => NativePhysicalReserveTable.reserve (roads) j.original.tree (named)
local notation "spare" => NativePhysicalReserveTable.spare (roads) j.original.tree (named)
local notation "height" => NativeColdLeaves.width j.original.tree

def tree := NativeRetimePayment.tree 2 (by decide) (metric)
local notation "t" => NativeQuotedMemoryService.tree q p D δ ε slot quoted j listed

theorem payment : NativeRetimePayment.Fits j.original.tree (t) :=
  NativeAdjacentPhysicalPlan.payment (quote) j.original.tree (w) (hierarchy q p D δ ε slot j listed) (named)
local notation "fit" => NativeQuotedMemoryService.payment q p D δ ε slot quoted j listed

def location : Addressing H H (t) :=
  ⟨j.original.location.ports,(named) ∘ backward (fit),forward (fit) ∘ j.original.location.address⟩

theorem ordinal (a : H) : OrderedCuts.rank ((location q p D δ ε slot quoted j listed).address a)=OrderedCuts.rank (j.original.location.address a) :=
  NativeRetimePayment.ordinal (fit) _

theorem paid (a b : H) (fee : ℝ) (was : NativeOldRegistration.localTest fee (j.original.location.address a) (j.original.location.address b)=true) :
    let loc := location q p D δ ε slot quoted j listed
    NativeOldRegistration.localTest fee (loc.address a) (loc.address b)=true :=
  (NativeOldRegistration.localTest_exact ..).mpr (NativeRetimePayment.paid (fit) fee _ _ ((NativeOldRegistration.localTest_exact ..).mp was))

theorem widths : CompleteNativeGrid.PositiveWidths (t) :=
  NativeAdjacentPhysicalPlan.widths (quote) j.original.tree (w) (hierarchy q p D δ ε slot j listed) (named)

def packets := NativeCappedPrepared.packets (L).source (spare) (roads) (reserve) (oldSlots).names (t) (widths q p D δ ε slot quoted j listed)
def prepare := NativeColdBuild.build (packets q p D δ ε slot quoted j listed) (reserve) (oldSlots).names (t) (widths q p D δ ε slot quoted j listed)

theorem prepares : (prepare q p D δ ε slot quoted j listed).isSome := by
  have shape := NativeRetimePayment.size (fit)
  exact NativeCappedPrepared.built (L).source (spare) (roads) (reserve) (oldSlots).names (t)
    (widths q p D δ ε slot quoted j listed) (shape.le.trans (Nat.le_of_lt Nat.lt_log2_self))

def compile := (prepare q p D δ ε slot quoted j listed).get (prepares q p D δ ε slot quoted j listed)
local notation "code" => NativeQuotedMemoryService.compile q p D δ ε slot quoted j listed

theorem normalized_at (dist : H→H→ℝ≥0) (triangle : ∀a b c,dist a c≤dist a b+dist b c)
    (agrees : NativeAdjacentPhysicalPlan.Agrees (quote) dist j.original.tree (named)) :
    NativeCappedGridResidency.Normal (code).depth (code).program none := by
  obtain ⟨c,found,safe⟩ := NativeAdjacentPhysicalPlan.compiled (quote) dist triangle (roads) (priced)
    j.original.tree (w) (hierarchy q p D δ ε slot j listed) (named) agrees
    (height) (oldSlots).names (L).source (Nat.le_of_lt Nat.lt_log2_self)
  have eq : c=(code) := Option.some.inj (found.symm.trans (Option.some_get _).symm)
  exact eq ▸ safe

def visitor := NativeSoftBodyBusiness.visit (oldSlots) (location q p D δ ε slot quoted j listed) (NativeCopiedReceipts.compiled (L))
  (NativeSoftBodyMemory.bank q p D δ ε slot) (NativeSoftBodyMemory.owner (NativeRoles.table (NativeGroupedSolve.geometry q p)))

def execute (before : ClosedPhysicalRoot.Book H H) :=
  let task := NativeCappedMemoryForest.task q p D δ ε slot j listed (reserve)
  NativeCappedKernel.begin (oldSlots) (code).leaders (visitor q p D δ ε slot quoted j listed) (code).program
    (task.opening before) (task.cap before) (NativeColdPhysical.mount (oldSlots)
      (NativePhysicalCalendar.initial before (task.quote before) (task.opening before)))

end UndirectedSSSP.NativeQuotedMemoryService
