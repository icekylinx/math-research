import NativeSoftBodyRecords
import NativeCappedMemoryDeadlines
import NativeCappedCutExecution
import NativeCappedPriorityJob

/-! Tagged cut chronology and scalar deadlines for the actual
interpreter whose physical observer selects its own soft roster. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option Elab.async false
namespace UndirectedSSSP.NativeSoftBodyCalendar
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

theorem obligations (j : J) (listed : j∈(L).jobs) :
    let compiled := program j listed
    let slots := NativeColdMount.slots q p D δ ε slot j listed
    Nonempty (NativeCappedShape.Shape slots compiled.code.leaders compiled.code.depth compiled.code.program j.original.location.handle) ∧
      NativeCappedTemporalLayout.Layout slots compiled.code.depth compiled.code.program j.original.location.handle ∧
        NativeCappedProgramRanges.Matches compiled.code.depth compiled.code.program (NativeColdBuild.full _) := by
  intro compiled slots
  let widths := NativeClockMemory.positive q p D δ ε slot j listed
  have made := NativeMemoryPhysicalProgram.compiled q p D δ ε slot j listed
  obtain ⟨other,stored,shape⟩ := NativeMemoryPhysicalPlan.prepared q p D δ ε slot j listed
  obtain rfl := Option.some.inj (made.symm.trans stored)
  exact ⟨shape,NativeCappedMemoryDeadlines.compiled_layout q p D δ ε slot j listed,
    NativeCappedProgramRanges.build compiled.geometry.packets compiled.geometry.reserve slots.names j.original.tree widths made⟩

theorem timely (j : J) (listed : j∈(L).jobs) (before : Book H H) :
    let compiled := program j listed
    let job := task j listed compiled.geometry.reserve
    let out := (begin q p D δ ε slot j listed before).1
    NativeCappedTimelyReceipt.History j.original.location (job.opening before) (NativeColdPhysical.physical out) := by
  intro compiled job out
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  obtain ⟨⟨shape⟩,layout,fits⟩ := obligations q p D δ ε slot j listed
  have inj : Function.Injective (fun a => (j.original.location.ports.template a).address) := by
    intro a b eq;change (j.original.location.ports.template a).address=(j.original.location.ports.template b).address at eq
    rw [(L).templates j listed a,(L).templates j listed b] at eq
    exact NativeCopiedRows.Copy.index_injective (Fin.ext eq)
  let law := NativeSoftBodyBusiness.business slots j.original.location (rows) (bank q p D δ ε slot) (owner (T)) (job.opening before)
    (NativeCappedStart.registered q p D δ ε slot j listed) inj (NativeColdMount.inverse q p D δ ε slot j listed)
  exact NativeCappedMemoryDeadlines.kernel slots compiled.code.leaders job (visitor q p D δ ε slot j listed) before law
    compiled.code.program shape layout fits

theorem cuts (j : J) (listed : j∈(L).jobs) (before : Book H H) :
    let compiled := program j listed
    let job := task j listed compiled.geometry.reserve
    let out := (begin q p D δ ε slot j listed before).1
    NativeCappedCutSpans.Span (NativeCappedCutSpans.Window ⟨id,id⟩ (job.opening before) (job.cap before)) [] out.samples := by
  intro compiled job out
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  let state := NativeColdPhysical.mount slots (job.initial before)
  obtain ⟨⟨shape⟩,layout,_⟩ := obligations q p D δ ε slot j listed
  have done_ := NativeCappedCutExecution.observed slots compiled.code.leaders (visitor q p D δ ε slot j listed) (by
    intro t term w path s
    cases term with
    | quiet => exact NativeCappedCutSpans.idle _ _
    | leaf b =>
      exact NativeCappedCutExecution.terminal slots j.original.location (NativeSoftBodyRecords.selected q p D δ ε slot j (path.embed (.vertex b)))
        (.leaf b) w path s)
    compiled.code.depth compiled.code.program j.original.location.handle shape layout ⟨none,.root (job.opening before) (job.cap before)⟩
    ⟨id,id⟩ NativeCappedCutSpans.root_path _ (NativeCappedCutExecution.first compiled.code.depth compiled.code.program (job.opening before)) state
  exact done_.1

end UndirectedSSSP.NativeSoftBodyCalendar
