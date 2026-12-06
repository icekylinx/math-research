import NativeQuotedRouting
import NativeQuotedObservations

/-! Root-owned certified itinerary quotes.

 Count actual body-local observations over the entire opened forest.
A physical copy appears in only one root. Within its root it fires
at most once, even when its passive price has already retired. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeQuotedOrder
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
variable {q p D δ ε slot routing}
open NativeQuotedObservations (Seen)
open GraphActivation (Extension)
variable {js : List (NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)}
  {start final_ : Book (Handle q D) (Handle q D)} {log : List (Entry q p D δ ε slot routing)}
variable (tr : NativeCappedRootAgenda.Trace (spec q p D δ ε slot routing) (NativeMemoryRegistration.raw q p D δ ε slot).seeds js start log final_)

include tr in
theorem ordered_roots (sorted : js.Pairwise (fun x y => x.original.id<y.original.id))
    (a b : E) (ha : a∈log) (hb : b∈log) :
    (a.job.original.id<b.job.original.id → Extension a.after b.before) ∧
    (a.job.original.id=b.job.original.id → a=b) := by
  induction tr with
  | nil => contradiction
  | skip _ _ _ ih => exact ih sorted.tail ha hb
  | step e tail ih =>
    have high (v : E) (included : v∈_) : e.job.original.id<v.job.original.id :=
      (List.pairwise_cons.mp sorted).1 v.job ((NativeCappedObserverTrace.sublist tail).subset (List.mem_map_of_mem (f:=fun x => x.job) included))
    rcases List.mem_cons.mp ha with rfl|inA <;> rcases List.mem_cons.mp hb with rfl|inB
    · exact ⟨fun lt => (Nat.lt_irrefl _ lt).elim,fun _ => rfl⟩
    · exact ⟨fun _ => (NativeCappedObserverTrace.contains tail (NativeQuotedObservations.origin q p D δ ε slot routing) b inB).1,fun eq => (Nat.ne_of_lt (high b inB) eq).elim⟩
    · have lt := high a inA
      exact ⟨fun bad => (Nat.lt_asymm lt bad).elim,fun eq => (Nat.ne_of_lt lt eq.symm).elim⟩
    · exact ih sorted.tail inA inB

theorem serial (e : E) (x : Sample H H e.job.original.tree) (used : x∈e.samples) :
    e.before.next≤x.reading.event.serial ∧ x.reading.event.serial<e.after.next := by
  have archive := e.records.1
  have there : x.reading.event∈NativeSoftBodyArchive.events e.samples := by
    simp only [NativeSoftBodyArchive.events,List.mem_reverse];exact List.mem_map_of_mem (f:=fun x => x.reading.event) used
  have placed := archive.serial.range x.reading.event there
  change e.before.next≤x.reading.event.serial ∧ x.reading.event.serial<(NativeColdPhysical.physical e.state).book.next
  rw [archive.count]
  simpa only [NativeSoftBodyArchive.events,List.length_reverse,List.length_map] using placed

variable {compare : DecidableLE ℝ} {a b : Handle q D}
theorem Seen.before_of_lt (x : Seen q p D δ ε slot routing compare a) (y : Seen q p D δ ε slot routing compare b)
    (h : x.root.job.original.id<y.root.job.original.id) : Extension x.root.after y.root.before :=
  (ordered_roots (run q p D δ ε slot routing compare).trace (NativeCappedMemoryForest.registered_order ..) x.root y.root x.opened y.opened).1 h

theorem Seen.unique_root (x : Seen q p D δ ε slot routing compare a) (y : Seen q p D δ ε slot routing compare b)
    (h : x.root.job.original.id=y.root.job.original.id) : x.root=y.root :=
  (ordered_roots (run q p D δ ε slot routing compare).trace (NativeCappedMemoryForest.registered_order ..) x.root y.root x.opened y.opened).2 h

theorem Seen.serial_of_lt (x : Seen q p D δ ε slot routing compare a) (y : Seen q p D δ ε slot routing compare b)
    (h : x.root.job.original.id<y.root.job.original.id) : x.sample.reading.event.serial<y.sample.reading.event.serial :=
  ((serial x.root _ x.archived).2.trans_le (Seen.before_of_lt x y h).next).trans_le (serial y.root _ y.archived).1

end UndirectedSSSP.NativeQuotedOrder
