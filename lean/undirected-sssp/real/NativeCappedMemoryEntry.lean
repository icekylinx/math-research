import NativeCappedIndexedJob
import NativeCappedMemoryPrices

/-! Prepare each registered root's code and numbered writer dispatch
once. A real root retains its actual boot book, capped state, and
erased provenance for the full physical entry. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
namespace UndirectedSSSP.NativeCappedMemoryForest

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeCopiedRows (Copy)
open NativePhysicalCalendar (Sample)
open ClosedPhysicalRoot (Book)
open OriginalOutput (Graph)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "R" => NativeCopiedReceipts.compiled L
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement
local notation "extent" => 8*q.addresses.size*(2*capacity q D)
local notation "program" => NativeMemoryPhysicalProgram.compile q p D δ ε slot

abbrev task (j : J) (listed : j∈(L).jobs) (reserve : Nat → ℝ) :=
  (NativeClockMemory.attach q p D reserve (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) j
    (NativeClockMemory.positive q p D δ ε slot j listed)).original

structure Prepared where
  job : J
  listed : job∈(L).jobs
  code : NativeMemoryPhysicalProgram.Program G (NativeCappedMemory.anchors q p D) job.original.tree
  code_eq : code=(program) job listed
  force : H → ℝ
  force_eq : ∀a,force a=NativeCalibratedWindows.roleForce (NativeGroupedSolve.geometry q p) (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) a.role
  writer : IndexedNativeCalendar.Dispatch job.original.location.ports R (extent) (R).batches.length

def prepare (shared : NativeCopiedForest.Shared (NativeRoles.table (NativeGroupedSolve.geometry q p)) (L).placement R)
    (force : H → ℝ) (force_eq : ∀a,force a=NativeCalibratedWindows.roleForce (NativeGroupedSolve.geometry q p) (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) a.role)
    (j : J) (listed : j∈(L).jobs) : Prepared q p D δ ε slot :=
  ⟨j,listed,(program) j listed,rfl,force,force_eq,NativeCopiedForest.writer shared j.original.location.ports ((L).templates j listed)⟩

def jobs : List (Prepared q p D δ ε slot) :=
  let shared := NativeCopiedForest.prepare (L).source (NativeRoles.table (NativeGroupedSolve.geometry q p)) (L).placement R
  let geometry := NativeGroupedSolve.geometry q p
  let upper := NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)
  let force := fun a : H => NativeCalibratedWindows.roleForce geometry upper a.role
  (L).jobs.attach.map fun v => prepare q p D δ ε slot shared force (fun _ => rfl) v.val v.property

theorem jobs_exact : (jobs q p D δ ε slot).map (·.job)=(L).jobs := by
  unfold jobs
  simp only [List.map_map]
  exact List.attach_map_subtype_val _

structure Entry where
  job : J
  listed : job∈(L).jobs
  before : Book H H
  state : NativeColdPhysical.State H H job.original.tree (NativeColdLeaves.width job.original.tree)
  entered : state=(NativeMemoryPhysicalProgram.execute q p D δ ε slot job listed ((program) job listed) before).1
  active : GraphForest.rootEnabled (L).seeds before job.original.id=true
  before_sound : PhysicalBusiness.Sound G q.source Copy.site before.physical
  before_history : DirectReceipts.History R before

variable {q p D δ ε slot}

abbrev Entry.after (e : Entry q p D δ ε slot) := e.state.store.machine.body
abbrev Entry.samples (e : Entry q p D δ ε slot) := e.state.samples

theorem Entry.archive (e : Entry q p D δ ε slot) :
    NativeColdArchive.Law e.job.original.location R q.source e.before.next (NativeColdPhysical.physical e.state) ∧
      ∀a,NativeCappedShape.Own e.job.original.location.handle a → a∈e.samples.map Sample.handle := by
  have done_ := NativeMemoryPhysicalProgram.samples q p D δ ε slot e.job e.listed e.before e.before_sound
  rw [←e.entered] at done_;exact done_

theorem Entry.history (e : Entry q p D δ ε slot) : DirectReceipts.History R e.after := by
  have history := NativeCappedMemoryEffects.actual q p D δ ε slot e.job e.listed e.before e.before_history
  dsimp only at history
  rw [←e.entered] at history;exact history.reads.1

theorem Entry.segment (e : Entry q p D δ ε slot) :
    NativePatchedForest.Segment (roots) e.before e.after ∧ GraphActivation.RootOrigin e.job.original.id e.before e.after := by
  let code := (program) e.job e.listed
  let attached := task q p D δ ε slot e.job e.listed code.geometry.reserve
  have reg := NativeCopiedForest.registered (HardeningPipeline.edges q.numerical) (L).source
    (NativeRoles.table (NativeGroupedSolve.geometry q p)) p.guard (L).placement (L).permits
  have result := NativeCappedBookExecution.begun (NativeColdMount.slots q p D δ ε slot e.job e.listed) code.code.leaders R
    (roots) reg attached code.code.program e.before
  unfold Entry.after;rw [e.entered]
  exact result

variable (q p D δ ε slot) (compare : DecidableLE ℝ)

def enter (addresses : Vector Nat (extent)) (j : Prepared q p D δ ε slot) (before : Book H H) (idx : NativeArchiveIndex.Tables D.count (extent))
    (valid : IndexedRootForest.Valid addresses before idx)
    (active : GraphForest.rootEnabled (L).seeds before j.job.original.id=true)
    (sound : PhysicalBusiness.Sound G q.source Copy.site before.physical) (hist : DirectReceipts.History R before) : Entry q p D δ ε slot := by
  let attached := task q p D δ ε slot j.job j.listed j.code.geometry.reserve
  let cached := {j.job.original with force:=fun _ => j.force}
  have prices : cached=attached := by
    have eq : j.force=fun a => NativeCalibratedWindows.roleForce (NativeGroupedSolve.geometry q p) (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) a.role := funext j.force_eq
    simp only [cached,eq,attached,task,NativeClockMemory.attach]
  let actual := NativeCappedIndexedJob.run (NativeColdMount.slots q p D δ ε slot j.job j.listed) j.code.code.leaders compare
    addresses cached j.writer j.code.code.program before idx
  refine ⟨j.job,j.listed,before,actual.1,?_,active,sound,hist⟩
  have eq := NativeCappedIndexedJob.run_exact (NativeColdMount.slots q p D δ ε slot j.job j.listed) j.code.code.leaders compare
    addresses cached j.writer j.code.code.program before idx valid
  have here := congrArg Prod.fst eq
  change actual.1=(NativeCappedProgram.begin _ _ j.job.original.location R _ (cached.opening before) (cached.cap before)
    (NativeColdPhysical.mount _ (cached.initial before))).1 at here
  simp only [show cached.opening before=attached.opening before from congrArg (·.opening before) prices,
    show cached.cap before=attached.cap before from congrArg (·.cap before) prices] at here
  have same : cached.initial before=attached.initial before := by
    unfold NativeRootForest.Job.initial
    rw [show cached.quote before=attached.quote before from congrArg (·.quote before) prices,
      show cached.opening before=attached.opening before from congrArg (·.opening before) prices]
    rfl
  rw [same] at here
  change actual.1=(NativeMemoryPhysicalProgram.execute q p D δ ε slot j.job j.listed j.code before).1 at here
  exact here.trans (congrArg (fun code => (NativeMemoryPhysicalProgram.execute q p D δ ε slot j.job j.listed code before).1) j.code_eq)

end UndirectedSSSP.NativeCappedMemoryForest
