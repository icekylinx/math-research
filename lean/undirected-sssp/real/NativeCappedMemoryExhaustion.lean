import NativeCappedCompiledShape

/-! Every actual twice-relocated memory job constructs its physical
program, closes the final cache, and produces a distinct physical
callback sample for every named site in its original tree. -/

noncomputable section
set_option maxHeartbeats 2500000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedMemoryExhaustion

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeClockGaps (Leg)
open NativeColdBuild (Packet Prepared)
open NativeCappedShape (Shape Own)
open NativePhysicalCalendar (Sample)
open PhysicalBusiness (Sound)
open NativeCopiedRows (Copy)
open OriginalOutput (Graph)
open MarkTree (Site)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "anchors" => NativeCappedMemory.anchors q p D
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

theorem prepared (spare : Nat → ℝ≥0) (roads : ∀a b,Leg G anchors a b) (reserve : Nat → ℝ) (positive : ∀i,0≤reserve i)
    (j : J) (listed : j∈(L).jobs) :
    let slots := NativeColdMount.slots q p D δ ε slot j listed
    let widths := NativeClockMemory.positive q p D δ ε slot j listed
    let table := NativeCappedPrepared.packets (L).source spare roads reserve slots.names j.original.tree widths
    ∃code,NativeCappedMemory.prepare q p D δ ε slot table reserve j listed=some code ∧
      Nonempty (Shape slots code.leaders code.depth code.program j.original.location.handle) := by
  intro slots widths table
  apply NativeCappedCompiledShape.build slots (L).source spare roads reserve positive j.original.tree widths (Nat.le_of_lt Nat.lt_log2_self)
  intro x
  rw [Nat.zero_add]
  change j.original.location.handle x=NativeColdGeometry.read (NativeColdLeaves.names j.original.tree j.original.location.handle) (OrderedCuts.rank x)
  exact (NativeColdGeometry.physical j.original.tree j.original.location.handle x).symm

theorem exhausted (spare : Nat → ℝ≥0) (roads : ∀a b,Leg G anchors a b) (reserve : Nat → ℝ) (positive : ∀i,0≤reserve i)
    (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) :
    let slots := NativeColdMount.slots q p D δ ε slot j listed
    let widths := NativeClockMemory.positive q p D δ ε slot j listed
    let table := NativeCappedPrepared.packets (L).source spare roads reserve slots.names j.original.tree widths
    ∃code,NativeCappedMemory.prepare q p D δ ε slot table reserve j listed=some code ∧
      let result := NativeCappedMemory.execute q p D δ ε slot j listed reserve book code
      result.2=none ∧ ∀a,Own j.original.location.handle a → result.1.store.machine.finished a=true := by
  intro slots widths table
  obtain ⟨code,compiled,⟨shape⟩⟩ := prepared q p D δ ε slot spare roads reserve positive j listed
  let root := (NativeClockMemory.attach q p D reserve (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) j widths).original
  obtain ⟨a,has⟩ := ArchiveRoot.occupied root.handles
  obtain ⟨lo,hi⟩ := ArchiveRoot.inside root.handles (root.quote book) a has
  have room : root.opening book≤(root.cap book).endpoint := lo.trans hi
  let start := NativeColdMount.mount q p D δ ε slot reserve j listed book
  exact ⟨code,compiled,NativeCappedExhaustion.physical slots code.leaders j.original.location (NativeCopiedReceipts.compiled L)
    code.program shape (root.opening book) (root.cap book).endpoint room start (fun _ _ => rfl)⟩

theorem samples (spare : Nat → ℝ≥0) (roads : ∀a b,Leg G anchors a b) (reserve : Nat → ℝ) (positive : ∀i,0≤reserve i)
    (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) (sound : Sound G q.source Copy.site book.physical) :
    let slots := NativeColdMount.slots q p D δ ε slot j listed
    let widths := NativeClockMemory.positive q p D δ ε slot j listed
    let table := NativeCappedPrepared.packets (L).source spare roads reserve slots.names j.original.tree widths
    ∃out,NativeCappedMemory.run q p D δ ε slot table reserve j listed book=some out ∧
      NativeColdArchive.Law j.original.location (NativeCopiedReceipts.compiled L) q.source book.next (NativeColdPhysical.physical out) ∧
      ∀a,Own j.original.location.handle a → a∈out.samples.map Sample.handle := by
  intro slots widths table
  obtain ⟨code,compiled,_,all⟩ := exhausted q p D δ ε slot spare roads reserve positive j listed book
  let out := (NativeCappedMemory.execute q p D δ ε slot j listed reserve book code).1
  have law := (NativeCappedMemory.actual q p D δ ε slot j listed reserve book code sound).archive
  refine ⟨out,?_,law,fun a owned => (law.marked a).mp (all a owned)⟩
  unfold NativeCappedMemory.run
  rw [show NativeCappedMemory.prepare q p D δ ε slot table reserve j listed=some code from compiled];rfl

end UndirectedSSSP.NativeCappedMemoryExhaustion
