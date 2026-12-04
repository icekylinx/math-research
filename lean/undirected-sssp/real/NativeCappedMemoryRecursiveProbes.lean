import NativeCappedRootRecursiveProbes
import NativeCappedMemoryProbeCost

/-! The all-depth bound on the literal body job needs only static normalization of its compiled windows. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option Elab.async false
namespace UndirectedSSSP.NativeCappedMemoryRecursiveProbes
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable {q : mask.Quotient} {p : Parameters} {D : Forest q.addresses.size} {δ ε : ℝ} {slot : Fin (capacity q D)}
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "code_" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
local notation "E" => NativeCappedMemoryForest.Entry q p D δ ε slot

def measured (e : E) :=
  let code := code_ e.job e.listed
  let job := NativeCappedMemoryForest.task q p D δ ε slot e.job e.listed code.geometry.reserve
  NativeCappedRootRecursiveProbes.measured (NativeColdMount.slots q p D δ ε slot e.job e.listed) code.code.leaders job
    (NativeCopiedReceipts.compiled L) e.before code.code.program

theorem actual (e : E) (norm : NativeCappedGridResidency.Normal (code_ e.job e.listed).code.depth (code_ e.job e.listed).code.program none) :
    (measured e:ℝ)≤NativeCappedRecursiveCredit.budget (code_ e.job e.listed).code.depth (code_ e.job e.listed).code.program := by
  let j := e.job
  let listed := e.listed
  let code := code_ j listed
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  let widths := NativeClockMemory.positive q p D δ ε slot j listed
  have made := NativeMemoryPhysicalProgram.compiled q p D δ ε slot j listed
  obtain ⟨candidate,good,⟨shape⟩⟩ := NativeMemoryPhysicalPlan.prepared q p D δ ε slot j listed
  obtain rfl := Option.some.inj (made.symm.trans good)
  have layout := NativeCappedMemoryDeadlines.compiled_layout q p D δ ε slot j listed
  have fits := NativeCappedProgramRanges.build code.geometry.packets code.geometry.reserve slots.names j.original.tree widths made
  have inj : Function.Injective (fun a => (j.original.location.ports.template a).address) := by
    intro a b eq
    change (j.original.location.ports.template a).address=(j.original.location.ports.template b).address at eq
    rw [(L).templates j listed a,(L).templates j listed b] at eq
    exact NativeCopiedRows.Copy.index_injective (Fin.ext eq)
  exact NativeCappedRootRecursiveProbes.job slots code.code.leaders (NativeCappedMemoryForest.task q p D δ ε slot j listed code.geometry.reserve)
    (NativeCopiedReceipts.compiled L) e.before code.code.program shape layout fits norm
    (NativeCappedStart.registered q p D δ ε slot j listed) inj (NativeColdMount.inverse q p D δ ε slot j listed)

end UndirectedSSSP.NativeCappedMemoryRecursiveProbes
