import NativeCappedFrontierExecution
import NativeCappedMemoryLayout
import NativeCappedMemoryPartition
import NativeMemoryPhysicalProgram

/-! The cached, fully constructed physical memory job meets every earlier
scalar deadline addressed to an observed receiver. This is a statement
about its real final archive, for arbitrary incoming books. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeCappedMemoryDeadlines

open scoped NNReal
open NativeColdProgram (Program Window fresh)
open NativeColdPhysical (State physical)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeCappedShape (Shape Own)
open NativeCappedTemporalLayout (Layout)
open NativeCappedFenceSweep (Bank)
open NativeCappedProgramRanges (Matches)
open NativeCappedTimelyReceipt (History)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T → V}
variable (slots : Handles A h) (leaders : Array (Index h))

omit [DecidableEq T] in
theorem kernel (j : NativeRootForest.Job A T) (business : NativeCappedKernel.Visitor A T j.tree h)
    (book : ClosedPhysicalRoot.Book A T)
    (law : NativeCappedFrontierDispatch.Business slots j.location.handle j.location.address business
      (fun s => History j.location (j.opening book) (physical s))) (p : Program G pts h k j.tree) (shape : Shape slots leaders k p j.location.handle)
    (layout : Layout slots k p j.location.handle) (fit : Matches k p (NativeColdBuild.full h)) :
    let state := NativeColdPhysical.mount slots (j.initial book)
    let out := (NativeCappedKernel.begin slots leaders business p (j.opening book) (j.cap book) state).1
    History j.location (j.opening book) (physical out) := by
  intro state out
  let win : Window := ⟨none,.root (j.opening book) (j.cap book)⟩
  let path : NativeClockPhysical.Path j.tree j.tree := ⟨id,id⟩
  let zone := NativeColdBuild.full h
  let P := fun s : State A T j.tree h => History j.location (j.opening book) (physical s)
  obtain ⟨a,member⟩ := ArchiveRoot.occupied j.handles
  have range := ArchiveRoot.inside j.handles (j.quote book) a member
  have bounded : j.opening book≤(j.cap book).endpoint := range.1.trans range.2
  have due : NativeSchedule.Contains win.2.lo win.2.hi (j.opening book) := ⟨le_rfl,bounded⟩
  have mounted := NativeColdPhysical.first slots (j.initial book)
  have fences := NativeCappedFenceCache.initial k p zone fit (j.opening book) (NativeCappedRoots.whole _)
  have done_ := NativeCappedFrontierExecution.run slots leaders j.location.handle j.location.address business P law k p zone _ shape layout fit
    win path (fun _ => rfl) (fun _ _ => rfl) (fresh k p (j.opening book)) state (fun _ => False) mounted.2 fences bounded
    (.inl ⟨_,rfl,due,fun _ _ => rfl⟩) (fun a ⟨x,named⟩ _ => (j.initial_key_inside book x a named).1)
    (show P state from ⟨NativeCappedOfferBook.initial j book,(fun _ h => by cases h),(fun _ h => by cases h)⟩)
  exact done_.1

theorem job (j : NativeRootForest.Job A T) (rows : PhysicalBusiness.GraphRows G point) (reg : NativePrices.Registered j.location.ports rows)
    (inj : Function.Injective (fun a => (j.location.ports.template a).address)) (inv : ∀x a,j.location.handle x=some a → j.location.address a=x)
    (book : ClosedPhysicalRoot.Book A T) (p : Program G pts h k j.tree) (shape : Shape slots leaders k p j.location.handle)
    (layout : Layout slots k p j.location.handle) (fit : Matches k p (NativeColdBuild.full h)) :
    let state := NativeColdPhysical.mount slots (j.initial book)
    let out := (NativeCappedProgram.begin slots leaders j.location rows p (j.opening book) (j.cap book) state).1
    History j.location (j.opening book) (physical out) := by
  dsimp only
  rw [←NativeCappedKernel.root slots leaders j.location rows]
  apply kernel slots leaders j (NativeCappedKernel.callback slots j.location rows) book _ p shape layout fit
  exact ⟨NativeCappedVisitor.physical slots j.location rows,NativeCappedFenceExecution.physical slots j.location rows,
     NativeCappedFrontierFloor.physical slots j.location rows,inv,NativeCappedTimelyReceipt.shrink j.location _,
     fun x _ cmd cuts s old floor => NativeCappedTimelyReceipt.leaf j.location _ rows reg inj slots x cmd cuts s old floor⟩

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "roads" => NativeMemoryPhysicalRoutes.roads q p D
local notation "code_" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
local notation "task" => fun reserve (j : J) (listed : j∈(L).jobs) =>
  (NativeClockMemory.attach q p D reserve (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) j
    (NativeClockMemory.positive q p D δ ε slot j listed)).original

theorem compiled_layout (j : J) (listed : j∈(L).jobs) :
    let compiled := code_ j listed
    let slots := NativeColdMount.slots q p D δ ε slot j listed
    Layout slots compiled.code.depth compiled.code.program j.original.location.handle := by
  intro compiled slots
  let widths := NativeClockMemory.positive q p D δ ε slot j listed
  have cfg : compiled.geometry=NativeMemoryPhysicalPlan.reference q p D δ ε slot j listed :=
    NativeMemoryPhysicalPlan.build_eq q p D δ ε slot j listed
  have pos : ∀i,0≤compiled.geometry.reserve i := by
    rw [cfg];exact NativePhysicalReserveTable.nonnegative roads j.original.tree j.original.location.handle
  have packets : compiled.geometry.packets=NativeCappedPrepared.packets (L).source compiled.geometry.spare roads compiled.geometry.reserve
      slots.names j.original.tree widths := by rw [cfg];rfl
  have made := NativeMemoryPhysicalProgram.compiled q p D δ ε slot j listed
  exact NativeCappedMemoryLayout.actual q p D δ ε slot compiled.geometry.spare roads compiled.geometry.reserve pos j listed compiled.code (packets ▸ made)

theorem actual (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) :
    let compiled := code_ j listed
    let out := (NativeMemoryPhysicalProgram.execute q p D δ ε slot j listed compiled book).1
    History j.original.location (((task) compiled.geometry.reserve j listed).opening book) (physical out) := by
  intro compiled out
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  let widths := NativeClockMemory.positive q p D δ ε slot j listed
  have made := NativeMemoryPhysicalProgram.compiled q p D δ ε slot j listed
  obtain ⟨p_,good,⟨shape⟩⟩ := NativeMemoryPhysicalPlan.prepared q p D δ ε slot j listed
  obtain rfl := Option.some.inj (made.symm.trans good)
  have layout := compiled_layout q p D δ ε slot j listed
  have fits := NativeCappedProgramRanges.build compiled.geometry.packets compiled.geometry.reserve slots.names j.original.tree widths made
  have inj : Function.Injective (fun a => (j.original.location.ports.template a).address) := by
    intro a b eq;change (j.original.location.ports.template a).address=(j.original.location.ports.template b).address at eq
    rw [(L).templates j listed a,(L).templates j listed b] at eq
    exact NativeCopiedRows.Copy.index_injective (Fin.ext eq)
  exact job slots compiled.code.leaders ((task) compiled.geometry.reserve j listed) (NativeCopiedReceipts.compiled L)
    (NativeCappedStart.registered q p D δ ε slot j listed) inj (NativeColdMount.inverse q p D δ ε slot j listed)
    book compiled.code.program shape layout fits

theorem received_bound (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) :
    let compiled := code_ j listed
    let out := (NativeMemoryPhysicalProgram.execute q p D δ ε slot j listed compiled book).1
    let opening := ((task) compiled.geometry.reserve j listed).opening book
    ∀x∈out.samples,∀o∈out.store.machine.body.offers,o.sentAt<x.reading.event.serial → o.targetRoot=j.original.location.ports.root →
      o.destination=x.reading.event.address → x.reading.event.key≤max opening o.scalar :=
  (actual q p D δ ε slot j listed book).received_bound

end UndirectedSSSP.NativeCappedMemoryDeadlines
