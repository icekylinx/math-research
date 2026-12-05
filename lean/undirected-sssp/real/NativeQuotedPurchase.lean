import NativeQuotedRouting
import NativeQuotedObservations
import NativeCopiedReadyRows

/-! Correctness with independently prepared certified root itineraries.

 First-purchaser provenance of an actual capped forest entry. Prior
roots cannot spend this ready item. Its first matching callback retains
the original tagged writes even if a later compatible sentinel sees it. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeQuotedPurchase
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (raw)
open NativeQuotedForestAgenda (run spec)
open NativeQuotedForestEntries (Entry)
open NativeQuotedObservations (Seen)
open NativeCappedObserverTrace (sublist)
open NativePhysicalCalendar (Sample)
open ClosedPhysicalRoot (Book)
open NativeCopiedRows (Registered)
open NativeCopiedReadyRows (Scope proxy)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable {q : mask.Quotient} {p : Parameters} {D : Forest q.addresses.size} {δ ε : ℝ} {slot : Fin (capacity q D)}
variable {routing : NativeQuotedRouting.Family q p D δ ε slot}
local notation "L" => raw q p D δ ε slot
local notation "H" => Handle q D
local notation "E" => Entry q p D δ ε slot routing
local notation "T" => NativeRoles.table (geometry q p)
local notation "rows" => NativeCopiedReceipts.compiled L
local notation "code_" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
variable (item : ReadyItems.Registration (NativeCopiedReceipts.compiled (raw q p D δ ε slot)))

variable {js : List (NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)} {start final_ : Book (Handle q D) (Handle q D)}
  {log : List (Entry q p D δ ε slot routing)}
theorem fresh (tr : NativeCappedRootAgenda.Trace (spec q p D δ ε slot routing) (L).seeds js start log final_) (ord : js.Pairwise (fun a b=>a.original.id<b.original.id))
    (input : item.id∉start.physical.spent) (e : E) (found : e∈log) (home : e.job.original.id=item.root) :
    item.id∉e.before.physical.spent := by
  induction tr with
  | nil => contradiction
  | skip j _ tail ih => exact ih ord.tail input found
  | step head tail ih =>
    rcases List.mem_cons.mp found with rfl|later
    · exact input
    · have admitted := (sublist tail).subset (List.mem_map_of_mem (f:=(spec q p D δ ε slot routing).declared) later)
      have before := (List.pairwise_cons.mp ord).1 e.job admitted
      exact ih ord.tail (head.untouched item input (before.trans_eq home).ne) later

variable (q p D δ ε slot routing) (compare : DecidableLE ℝ)
local notation "O" => Seen q p D δ ε slot routing compare
local notation "ops" => NativeRoles.operations (HardeningPipeline.edges q.numerical) T p.guard
theorem earlier {a : H} (x : O a) (r : NativeMemoryOperating.currentRow q D)
    (kept : r∈NativeCopiedRows.register ops (L).placement (L).permits) (ready : r.op.dispatch=.ready)
    (live : (L).placement.live (proxy r)=true) (scope : Scope T (L).placement a r) (z : ℝ≥0)
    (retired : x.record.2.bank.done r.tail=some z) {real : r.op.head.role.real=true} (effect : r.op.effect=.scalar real) :
    let target := NativeCopiedRows.fire T (L).placement r.head
    let price := NativeCopiedProxyTimes.charge q p r z
    ∃past∈x.root.samples,past.reading.event.serial≤x.record.1.serial ∧ past.reading.event.root=(L).placement.root a ∧
      past.snapshot.bank.done r.tail=some z ∧ ProxyCalendar.emit past.reading.event target price
        (fun _ => past.reading.cut (x.root.job.original.location.address (x.root.job.original.location.ports.destination target)))∈x.root.after.offers := by
  intro target price
  let it := NativeCopiedReadyRows.item T p.guard (L).placement (L).permits r kept ready live
  have same : x.root.job.original.id=it.root := x.home.trans scope.root
  have initial := fresh it (run q p D δ ε slot routing compare).trace (NativeCappedMemoryForest.registered_order ..)
    (by simp [GraphForest.initial,PhysicalBusiness.initial]) x.root x.opened same
  have matchAt : ReadyItems.Matching it x.record.1 := by
    change x.sample.reading.event.kind=_ ∧ x.sample.reading.event.root=_ ∧ x.sample.reading.event.body=_ ∧ x.sample.reading.event.container=_
    rw [x.logged.template]
    change (x.root.job.original.location.ports.template x.sample.handle).kind=_ ∧ x.root.job.original.id=_ ∧
      (x.root.job.original.location.ports.template x.sample.handle).body=_ ∧ (x.root.job.original.location.ports.template x.sample.handle).container=_
    rw [x.handle,(L).templates x.root.job x.root.listed _]
    exact ⟨by change a.role.role.kind=_; rw [scope.first];rfl,same,scope.body,scope.container⟩
  obtain ⟨past,used,ord,sent⟩ := (x.root.ready it initial).observed x.sample x.archived matchAt z retired
  refine ⟨past,used,ord,sent.1.2.1.trans scope.root.symm,sent.2.1,?_⟩
  apply sent.2.2 (r.business T (L).placement) (List.mem_singleton_self _) target price
  simp [RegisteredReceivers.intended,Registered.business,effect,target,price,NativeCopiedProxyTimes.charge]

end UndirectedSSSP.NativeQuotedPurchase
