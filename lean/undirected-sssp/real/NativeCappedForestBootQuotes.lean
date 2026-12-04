import NativeCappedBootUpper
import NativeCappedMemoryForest

/-! Each actual archived copy fires no later than its boot quote,
hence no later than its calibrated forcing deadline. The bound also
covers the first event of a root with no previously received offer. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeCappedMemoryForest
open scoped NNReal
open NativeColdPhysical (physical)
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
local notation "attachedJob" => fun reserve (j : J) (listed : j∈(L).jobs) =>
  (NativeClockMemory.attach q p D reserve (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) j
    (NativeClockMemory.positive q p D δ ε slot j listed)).original

theorem boot_upper (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) :
    let compiled := code_ j listed
    let job := (attachedJob) compiled.geometry.reserve j listed
    let out := (NativeMemoryPhysicalProgram.execute q p D δ ε slot j listed compiled book).1
    NativeCappedBootUpper.Upper (job.quote book) out := by
  intro compiled job out
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  let widths := NativeClockMemory.positive q p D δ ε slot j listed
  have made := NativeMemoryPhysicalProgram.compiled q p D δ ε slot j listed
  obtain ⟨p_,good,⟨shape⟩⟩ := NativeMemoryPhysicalPlan.prepared q p D δ ε slot j listed
  obtain rfl := Option.some.inj (made.symm.trans good)
  have positive := NativePhysicalReserveTable.nonnegative roads j.original.tree j.original.location.handle
  have layout := NativeCappedMemoryLayout.actual q p D δ ε slot compiled.geometry.spare roads compiled.geometry.reserve positive j listed compiled.code made
  have fits := NativeCappedProgramRanges.build compiled.geometry.packets compiled.geometry.reserve slots.names j.original.tree widths made
  have inj : Function.Injective (fun a => (j.original.location.ports.template a).address) := by
    intro a b eq;change (j.original.location.ports.template a).address=(j.original.location.ports.template b).address at eq
    rw [(L).templates j listed a,(L).templates j listed b] at eq
    exact NativeCopiedRows.Copy.index_injective (Fin.ext eq)
  exact NativeCappedBootUpper.job slots compiled.code.leaders ((attachedJob) compiled.geometry.reserve j listed) (NativeCopiedReceipts.compiled L)
    (NativeCappedStart.registered q p D δ ε slot j listed) inj (NativeColdMount.inverse q p D δ ε slot j listed)
    book compiled.code.program shape layout fits

variable {q p D δ ε slot}
variable {compare : DecidableLE ℝ} {a : Handle q D}
theorem Seen.quote_upper (x : Seen q p D δ ε slot compare a) :
    let j := x.root.job
    let job := (attachedJob) (code_ j x.root.listed).geometry.reserve j x.root.listed
    x.sample.reading.event.key ≤ job.quote x.root.before a := by
  have upper := boot_upper q p D δ ε slot x.root.job x.root.listed x.root.before
  dsimp only at upper
  rw [←x.root.entered] at upper
  have sample := upper.2 x.sample x.archived
  rw [x.handle] at sample
  exact sample

private theorem current_force (address : Nat) (force : ℝ) (os : List ProxyCalendar.Offer) :
    ScalarExecution.current address force os≤force := by
  induction os with
  | nil => exact le_rfl
  | cons _ _ ih => rw [ScalarExecution.current];split
                   · exact (min_le_right _ _).trans ih
                   · exact ih

theorem Seen.force_upper (x : Seen q p D δ ε slot compare a) :
    x.sample.reading.event.key≤NativeCalibratedWindows.roleForce (NativeGroupedSolve.geometry q p)
      (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) a.role :=
  x.quote_upper.trans (current_force _ _ _)

end UndirectedSSSP.NativeCappedMemoryForest
