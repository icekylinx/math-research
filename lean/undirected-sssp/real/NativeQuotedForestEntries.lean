import NativeQuotedRouting
import NativeQuotedRootEffects
import NativeSoftBodyEntries

/-! Root-owned certified itinerary quotes.

 Each opened soft-body-aware root retains its own physical before
and after books. Scalar and exterior writes, first-purchaser
provenance, and the indexed activation prefix use these same books. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeQuotedForestEntries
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
variable (routing : NativeQuotedRouting.Family q p D δ ε slot)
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
  executed : state=NativeQuotedRootRecords.run q p D δ ε slot (routing job listed) job listed before
  active : GraphForest.rootEnabled (L).seeds before job.original.id=true
  sound : PhysicalBusiness.Sound G q.source Copy.site before.physical
  incoming : DirectReceipts.History (rows) before

variable {q p D δ ε slot routing}
abbrev Entry.after (e : Entry q p D δ ε slot routing) := e.state.store.machine.body
abbrev Entry.samples (e : Entry q p D δ ε slot routing) := e.state.samples

theorem Entry.records (e : Entry q p D δ ε slot routing) :
    NativeSoftBodyArchive.Law e.job.original.location (NativeSoftBodyRecords.selected q p D δ ε slot e.job) q.source e.before.next
        (NativeColdPhysical.physical e.state) ∧ ∀a,Own e.job.original.location.handle a → a∈e.samples.map Sample.handle := by
  have facts := NativeQuotedRootRecords.actual q p D δ ε slot (routing e.job e.listed) e.job e.listed e.before e.sound
  rw [←e.executed] at facts
  exact facts

theorem Entry.effects (e : Entry q p D δ ε slot routing) :
    NativeCappedMemoryEffects.History e.job.original.location (rows) (NativeColdPhysical.physical e.state) := by
  rw [e.executed]
  exact NativeQuotedRootEffects.actual q p D δ ε slot (routing e.job e.listed) e.job e.listed e.before e.incoming

theorem Entry.ready (e : Entry q p D δ ε slot routing) (i : ReadyItems.Registration (rows)) (fresh : i.id∉e.before.physical.spent) :
    NativeReadyChronology.History i e.job.original.location (NativeColdPhysical.physical e.state) := by
  rw [e.executed]
  exact NativeQuotedRootEffects.ready q p D δ ε slot (routing e.job e.listed) e.job e.listed e.before i fresh

theorem Entry.untouched (e : Entry q p D δ ε slot routing) (i : ReadyItems.Registration (rows)) (fresh : i.id∉e.before.physical.spent)
    (other : e.job.original.id≠i.root) : i.id∉e.after.physical.spent := by
  let code := NativeQuotedMemoryService.compile q p D δ ε slot (routing e.job e.listed) e.job e.listed
  let loc := NativeQuotedMemoryService.location q p D δ ε slot (routing e.job e.listed) e.job e.listed
  let reserve := NativePhysicalReserveTable.reserve ((fun a b => (routing e.job e.listed a b).leg)) e.job.original.tree e.job.original.location.handle
  let job := task e.job e.listed reserve
  let first := NativePhysicalCalendar.initial (tree:=NativeQuotedMemoryService.tree q p D δ ε slot (routing e.job e.listed) e.job e.listed) e.before (job.quote e.before) (job.opening e.before)
  let slots := NativeColdMount.slots q p D δ ε slot e.job e.listed
  let family := NativeSoftBodyBusiness.atSite loc (rows) (bank q p D δ ε slot) (owner (T))
  unfold Entry.after
  rw [e.executed]
  apply NativeCappedObservedTransactions.run slots code.leaders loc family
    (fun b _ _ => i.id∉b.physical.spent) _ _ code.program _ _ _ (NativeColdPhysical.mount slots first) fresh
  intro x a _ cuts z st _ old
  let c := ClosedPhysicalRoot.event e.job.original.location.ports a z st.book.next
  let cut := NativePhysicalCalendar.cutsFor loc cuts
  let row := family x
  let localItem := NativeSoftBodyEffects.item (r:=(rows)) (s:=row) rfl i
  let snap := row.passive (ClosedPhysicalRoot.gate e.job.original.location.ports cut) c st.book.physical
  let out := NativePhysicalCalendar.act loc row x a cuts c st
  have drain := ReadyItems.drain row localItem c snap (fun y => cut (e.job.original.location.ports.destination y))
  change i.id∉out.book.physical.spent
  dsimp only [out]
  rw [NativePhysicalCalendar.act_book]
  intro used
  rcases drain.1.mp used with prior|⟨matching,_,_⟩
  · exact old prior
  · exact other matching.2.1

theorem Entry.segment (e : Entry q p D δ ε slot routing) :
    NativePatchedForest.Segment (roots) e.before e.after ∧ GraphActivation.RootOrigin e.job.original.id e.before e.after := by
  let code := NativeQuotedMemoryService.compile q p D δ ε slot (routing e.job e.listed) e.job e.listed
  let loc := NativeQuotedMemoryService.location q p D δ ε slot (routing e.job e.listed) e.job e.listed
  let reserve := NativePhysicalReserveTable.reserve ((fun a b => (routing e.job e.listed a b).leg)) e.job.original.tree e.job.original.location.handle
  let job := task e.job e.listed reserve
  let first := NativePhysicalCalendar.initial (tree:=NativeQuotedMemoryService.tree q p D δ ε slot (routing e.job e.listed) e.job e.listed) e.before (job.quote e.before) (job.opening e.before)
  let slots := NativeColdMount.slots q p D δ ε slot e.job e.listed
  let family := NativeSoftBodyBusiness.atSite loc (rows) (bank q p D δ ε slot) (owner (T))
  have reg := NativeCopiedForest.registered (HardeningPipeline.edges q.numerical) (L).source
    (NativeRoles.table (geometry q p)) p.guard (L).placement (L).permits
  unfold Entry.after
  rw [e.executed]
  apply NativeCappedObservedTransactions.run slots code.leaders loc family
    (fun b _ _ => NativePatchedForest.Segment (roots) e.before b ∧ GraphActivation.RootOrigin e.job.original.id e.before b)
    _ _ code.program _ _ _ (NativeColdPhysical.mount slots first)
    ⟨NativePatchedForest.Segment.start ..,GraphActivation.Extension.refl _,fun _ old => .inl old⟩
  intro x a _ cuts z st _ old
  dsimp only
  rw [NativePhysicalCalendar.act_book]
  exact NativeCappedBookExecution.transaction loc (family x) (roots) reg e.before st.book old _ a z

end UndirectedSSSP.NativeQuotedForestEntries
