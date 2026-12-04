import NativeCappedFenceExecution
import NativeCappedMemoryExhaustion

/-! The program mounted on an actual relocated memory job enters with
the full live tape, and all nested saved leases and lookups use the
single physical blocked bank. -/

noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedMemoryPartition

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeCappedFenceSweep (Bank)
open NativeCappedProgramRanges (Matches)
open NativeCappedFenceExecution (Answer)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "anchors" => NativeCappedMemory.anchors q p D
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

theorem actual (j : J) (listed : j∈(L).jobs) (reserve : Nat → ℝ) (book : ClosedPhysicalRoot.Book H H)
    (table : Array (Option (NativeColdBuild.Packet G anchors))) (code : NativeColdBuild.Prepared G anchors (NativeColdLeaves.width j.original.tree) j.original.tree)
    (compiled : NativeCappedMemory.prepare q p D δ ε slot table reserve j listed=some code) :
    let slots := NativeColdMount.slots q p D δ ε slot j listed
    let out := NativeCappedMemory.execute q p D δ ε slot j listed reserve book code
    Answer slots code.depth code.program (NativeColdBuild.full _) (fun _ => False) out := by
  intro slots out
  let widths := NativeClockMemory.positive q p D δ ε slot j listed
  let zone := NativeColdBuild.full (NativeColdLeaves.width j.original.tree)
  let root := (NativeClockMemory.attach q p D reserve (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) j widths).original
  let state := NativeColdMount.mount q p D δ ε slot reserve j listed book
  let win : NativeColdProgram.Window := ⟨none,.root (root.opening book) (root.cap book)⟩
  let path : NativeClockPhysical.Path j.original.tree j.original.tree := ⟨id,id⟩
  let first := NativeColdProgram.fresh code.depth code.program (root.opening book)
  have structure_ : Matches code.depth code.program zone := NativeCappedProgramRanges.build table reserve slots.names j.original.tree widths compiled
  have mounted := NativeColdMount.mounted q p D δ ε slot reserve j listed book
  have bank : Bank slots state (fun _ => False) := ⟨mounted.2.1,mounted.2.2⟩
  have valid := NativeCappedFenceCache.initial code.depth code.program zone structure_ (root.opening book) (NativeCappedRoots.whole _)
  have ran := NativeCappedFenceExecution.run slots code.leaders (NativeCappedKernel.callback slots j.original.location (NativeCopiedReceipts.compiled L))
    (NativeCappedFenceExecution.physical slots j.original.location (NativeCopiedReceipts.compiled L)) code.depth code.program zone structure_
    win path first state (fun _ => False) bank valid
  have equal := NativeCappedKernel.physical slots code.leaders j.original.location (NativeCopiedReceipts.compiled L) code.depth code.program win path first state
  rw [equal] at ran
  exact ran

end UndirectedSSSP.NativeCappedMemoryPartition
