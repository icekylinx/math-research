import NativeQuotedRouting
import NativeQuotedForestAgenda
import NativeCappedObserverTrace
import NativeCappedMemoryAdmission

/-! Root-owned certified itinerary quotes.

 The real body-aware pass exposes its unique sample, the selected
passive snapshot, and the final physical book at every active real
memory handle. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeQuotedObservations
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

open NativeQuotedForestEntries (Entry)
open NativeQuotedForestAgenda (run spec)
local notation "E" => Entry q p D δ ε slot routing
variable (compare : DecidableLE ℝ)

structure Seen (a : H) where
  root : E
  opened : root∈(run q p D δ ε slot routing compare).opened
  sample : Sample H H root.job.original.tree
  archived : sample∈root.samples
  logged : NativePhysicalCalendar.Logged root.job.original.location
    (NativeSoftBodyRecords.selected q p D δ ε slot root.job sample.reading.address) sample (run q p D δ ε slot routing compare).book
  handle : sample.handle=a
  home : root.job.original.id=(L).placement.root a

theorem origin (e : E) :
    GraphActivation.RootOrigin ((spec q p D δ ε slot routing).root e.job).val e.before e.after :=
  e.job.named.symm ▸ e.segment.2

theorem seen (j : J) (listed : j∈(L).jobs) (a : H) (here : Own j.original.location.handle a)
    (hot : GraphForest.rootEnabled (L).seeds (run q p D δ ε slot routing compare).book j.original.id=true) :
    Nonempty (Seen q p D δ ε slot routing compare a) := by
  let result := run q p D δ ε slot routing compare
  have jobs := NativeCappedMemoryForest.registered_order q p D δ ε slot
  have order : (L).jobs.Pairwise (fun x y => (spec q p D δ ε slot routing).root x<(spec q p D δ ε slot routing).root y) := by
    apply jobs.imp;intro x y h
    change x.root.val<y.root.val
    rw [x.named,y.named];exact h
  obtain ⟨e,inside,placed⟩ := NativeCappedObserverTrace.active result.trace (origin q p D δ ε slot routing) order j listed (j.named.symm ▸ hot)
  change e.job=j at placed
  subst j
  obtain ⟨s,mem,handle⟩ := List.mem_map.mp (e.records.2 a here)
  have source := e.records.1.logged s mem
  have extends_ := (NativeCappedObserverTrace.contains result.trace (origin q p D δ ε slot routing) e inside).2
  exact ⟨⟨e,inside,s,mem,⟨source.assigned,extends_.event _ source.event,extends_.sample _ source.sample,source.template,source.passive⟩,
    handle,NativeCappedMemoryForest.routed q p D δ ε slot e.job e.listed a here⟩⟩

theorem live (a : H) (on : (L).placement.live a=true) (real : NativeBaseJobs.real (T) a.role=true)
    (active : GraphForest.rootEnabled (L).seeds (run q p D δ ε slot routing compare).book ((L).placement.root a)=true) :
    Nonempty (Seen q p D δ ε slot routing compare a) := by
  obtain ⟨j,listed,home,own⟩ := NativeCappedMemoryForest.cover_real q p D δ ε slot a on real
  exact seen q p D δ ε slot routing compare j listed a own (home ▸ active)

variable {q p D δ ε slot routing compare} {a : Handle q D}
abbrev Seen.record (x : Seen q p D δ ε slot routing compare a) := (x.sample.reading.event,x.sample.snapshot)

theorem Seen.address (x : Seen q p D δ ε slot routing compare a) : x.record.1.address=a.index.val := by
  change x.sample.reading.event.address=_
  rw [x.logged.template]
  change (x.root.job.original.location.ports.template x.sample.handle).address=_
  rw [(L).templates x.root.job x.root.listed _,x.handle]
  rfl

theorem Seen.root_id (x : Seen q p D δ ε slot routing compare a) : x.record.1.root=(L).placement.root a := by
  change x.sample.reading.event.root=_
  rw [x.logged.template];exact x.home

theorem Seen.owner (x : Seen q p D δ ε slot routing compare a) (body : Fin (geometry q p).bodyCount)
    (own : (geometry q p).owner.get a.site=some body) (ticket : H) :
    ticket∈(NativeSoftBodyRecords.selected q p D δ ε slot x.root.job x.sample.reading.address).tickets ↔
      ticket∈(rows).tickets ∧ (geometry q p).owner.get ticket.site=some body := by
  have assigned := x.logged.assigned.trans (congrArg some x.handle)
  change ticket∈NativeSoftBodyBusiness.read (bank q p D δ ε slot)
    ((x.root.job.original.location.handle x.sample.reading.address).bind (NativeSoftBodyMemory.owner (T))) ↔ _
  rw [assigned]
  have registered : NativeSoftBodyMemory.owner (T) a=some body := by simpa only [NativeSoftBodyMemory.owner,NativeRoles.table_read] using own
  simp only [Option.bind_some,registered]
  exact NativeSoftBodyMemory.member q p D δ ε slot body ticket

end UndirectedSSSP.NativeQuotedObservations
