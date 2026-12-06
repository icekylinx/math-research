import NativeSoftBodyMemory
import NativeSoftBodyArchive

/-! The actual body-restricted interpreter closes every named leaf.
Every callback has an ordered, unique archive record with the
snapshot of the observer's own passive rows. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeSoftBodyRecords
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

def selected (j : J) := NativeSoftBodyBusiness.atSite j.original.location (rows) (bank q p D δ ε slot) (owner (T))

theorem exhausted (j : J) (listed : j∈(L).jobs) (before : Book H H) :
    let result := begin q p D δ ε slot j listed before
    result.2=none ∧ ∀a,Own j.original.location.handle a → result.1.store.machine.finished a=true := by
  let compiled := NativeMemoryPhysicalProgram.compile q p D δ ε slot j listed
  let job := NativeCappedMemoryForest.task q p D δ ε slot j listed compiled.geometry.reserve
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  obtain ⟨code,stored,⟨shape⟩⟩ := NativeMemoryPhysicalPlan.prepared q p D δ ε slot j listed
  have same : code=compiled.code := Option.some.inj (stored.symm.trans (NativeMemoryPhysicalProgram.compiled q p D δ ε slot j listed))
  rw [same] at shape
  obtain ⟨a,has⟩ := ArchiveRoot.occupied job.handles
  obtain ⟨lo,hi⟩ := ArchiveRoot.inside job.handles (job.quote before) a has
  exact NativeCappedExhaustion.root slots compiled.code.leaders (visitor q p D δ ε slot j listed) j.original.location.handle
    (NativeSoftBodyBusiness.roster slots _ (rows) _ _) compiled.code.program shape _ _ (lo.trans hi)
    (NativeColdPhysical.mount slots (job.initial before)) (fun _ _ => rfl)

theorem actual (j : J) (listed : j∈(L).jobs) (before : Book H H)
    (sound : PhysicalBusiness.Sound G q.source Copy.site before.physical) :
    let out := (begin q p D δ ε slot j listed before).1
    NativeSoftBodyArchive.Law j.original.location (selected q p D δ ε slot j) q.source before.next (NativeColdPhysical.physical out) ∧
      ∀a,Own j.original.location.handle a → a∈out.samples.map Sample.handle := by
  let compiled := NativeMemoryPhysicalProgram.compile q p D δ ε slot j listed
  let job := NativeCappedMemoryForest.task q p D δ ε slot j listed compiled.geometry.reserve
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  let family := selected q p D δ ε slot j
  have start := NativeSoftBodyArchive.initial j.original.location family q.source before (job.quote before) (job.opening before) sound
  have records := NativeSoftBodyArchive.run j.original.location family q.source before.next slots compiled.code.leaders compiled.code.program
    (job.opening before) (job.cap before) (NativeColdPhysical.mount slots (job.initial before)) start
  exact ⟨records,fun a own => (records.marked a).mp ((exhausted q p D δ ε slot j listed before).2 a own)⟩

end UndirectedSSSP.NativeSoftBodyRecords
