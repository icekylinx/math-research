import NativeSoftBodyEffects
import NativeSoftBodyCalendar

/-! Each opened soft-body-aware root retains its own physical before
and after books. Scalar and exterior writes, first-purchaser
provenance, and the indexed activation prefix use these same books. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeSoftBodyEntries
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

local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement

structure Entry where
  job : J
  listed : job∈(L).jobs
  before : Book H H
  state : NativeColdPhysical.State H H job.original.tree (NativeColdLeaves.width job.original.tree)
  executed : state=(begin q p D δ ε slot job listed before).1
  active : GraphForest.rootEnabled (L).seeds before job.original.id=true
  sound : PhysicalBusiness.Sound G q.source Copy.site before.physical
  incoming : DirectReceipts.History (rows) before

variable {q p D δ ε slot}
abbrev Entry.after (e : Entry q p D δ ε slot) := e.state.store.machine.body
abbrev Entry.samples (e : Entry q p D δ ε slot) := e.state.samples

theorem Entry.records (e : Entry q p D δ ε slot) :
    NativeSoftBodyArchive.Law e.job.original.location (NativeSoftBodyRecords.selected q p D δ ε slot e.job) q.source e.before.next
        (NativeColdPhysical.physical e.state) ∧ ∀a,Own e.job.original.location.handle a → a∈e.samples.map Sample.handle := by
  have facts := NativeSoftBodyRecords.actual q p D δ ε slot e.job e.listed e.before e.sound
  rw [←e.executed] at facts
  exact facts

theorem Entry.effects (e : Entry q p D δ ε slot) :
    NativeCappedMemoryEffects.History e.job.original.location (rows) (NativeColdPhysical.physical e.state) := by
  let code := program e.job e.listed
  let job := task e.job e.listed code.geometry.reserve
  let slots := NativeColdMount.slots q p D δ ε slot e.job e.listed
  rw [e.executed]
  apply NativeSoftBodyEffects.run _ (rows) (NativeSoftBodyRecords.selected q p D δ ε slot e.job) (fun _ => rfl) slots code.code.leaders
    code.code.program (job.opening e.before) (job.cap e.before) (NativeColdPhysical.mount slots (job.initial e.before))
  constructor
  · intro _ empty;cases empty
  · exact ⟨e.incoming,(fun _ empty => by cases empty),fun _ empty => by cases empty⟩

theorem Entry.ready (e : Entry q p D δ ε slot) (i : ReadyItems.Registration (rows)) (fresh : i.id∉e.before.physical.spent) :
    NativeReadyChronology.History i e.job.original.location (NativeColdPhysical.physical e.state) := by
  let code := program e.job e.listed
  let job := task e.job e.listed code.geometry.reserve
  let slots := NativeColdMount.slots q p D δ ε slot e.job e.listed
  rw [e.executed]
  apply NativeSoftBodyEffects.purchases _ (rows) (NativeSoftBodyRecords.selected q p D δ ε slot e.job) (fun _ => rfl) slots code.code.leaders i
    code.code.program (job.opening e.before) (job.cap e.before) (NativeColdPhysical.mount slots (job.initial e.before))
  constructor
  · intro _ empty;cases empty
  · exact fun spent => (fresh spent).elim
  · intro _ empty;cases empty

theorem Entry.untouched (e : Entry q p D δ ε slot) (i : ReadyItems.Registration (rows)) (fresh : i.id∉e.before.physical.spent)
    (other : e.job.original.id≠i.root) : i.id∉e.after.physical.spent := by
  let code := program e.job e.listed
  let job := task e.job e.listed code.geometry.reserve
  let slots := NativeColdMount.slots q p D δ ε slot e.job e.listed
  let family := NativeSoftBodyRecords.selected q p D δ ε slot e.job
  unfold Entry.after
  rw [e.executed]
  apply NativeCappedObservedTransactions.run slots code.code.leaders e.job.original.location family
    (fun b _ _ => i.id∉b.physical.spent) _ _ code.code.program _ _ _ (NativeColdPhysical.mount slots (job.initial e.before)) fresh
  intro x a _ cuts z st _ old
  let c := ClosedPhysicalRoot.event e.job.original.location.ports a z st.book.next
  let cut := NativePhysicalCalendar.cutsFor e.job.original.location cuts
  let row := family x
  let localItem := NativeSoftBodyEffects.item (r:=(rows)) (s:=row) rfl i
  let snap := row.passive (ClosedPhysicalRoot.gate e.job.original.location.ports cut) c st.book.physical
  let out := NativePhysicalCalendar.act e.job.original.location row x a cuts c st
  have drain := ReadyItems.drain row localItem c snap (fun y => cut (e.job.original.location.ports.destination y))
  change i.id∉out.book.physical.spent
  dsimp only [out]
  rw [NativePhysicalCalendar.act_book]
  intro used
  rcases drain.1.mp used with prior|⟨matching,_,_⟩
  · exact old prior
  · exact other matching.2.1

theorem Entry.segment (e : Entry q p D δ ε slot) :
    NativePatchedForest.Segment (roots) e.before e.after ∧ GraphActivation.RootOrigin e.job.original.id e.before e.after := by
  let code := program e.job e.listed
  let job := task e.job e.listed code.geometry.reserve
  let slots := NativeColdMount.slots q p D δ ε slot e.job e.listed
  let family := NativeSoftBodyRecords.selected q p D δ ε slot e.job
  have reg := NativeCopiedForest.registered (HardeningPipeline.edges q.numerical) (L).source
    (NativeRoles.table (geometry q p)) p.guard (L).placement (L).permits
  unfold Entry.after
  rw [e.executed]
  apply NativeCappedObservedTransactions.run slots code.code.leaders e.job.original.location family
    (fun b _ _ => NativePatchedForest.Segment (roots) e.before b ∧ GraphActivation.RootOrigin e.job.original.id e.before b)
    _ _ code.code.program _ _ _ (NativeColdPhysical.mount slots (job.initial e.before))
    ⟨NativePatchedForest.Segment.start ..,GraphActivation.Extension.refl _,fun _ old => .inl old⟩
  intro x a _ cuts z st _ old
  dsimp only
  rw [NativePhysicalCalendar.act_book]
  exact NativeCappedBookExecution.transaction e.job.original.location (family x) (roots) reg e.before st.book old _ a z

end UndirectedSSSP.NativeSoftBodyEntries
