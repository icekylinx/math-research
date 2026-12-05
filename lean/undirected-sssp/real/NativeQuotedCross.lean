import NativeQuotedRouting
import NativeQuotedForce
import NativeQuotedOrder
import NativeCappedMemoryCross
import NativeCopiedProxyTimes

/-! Correctness with independently prepared certified root itineraries.

 An actual emitted offer to a later capped root activates its real
receiver. Its archived scalar bounds both the opening and the receiver's
physical key, including tickets reached after a capped restart. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeQuotedCross
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (micro raw)
open NativeQuotedForestAgenda (run spec)
open NativeQuotedForestEntries (Entry)
open NativeQuotedObservations (Seen)
open ProxyCalendar (Offer)
open ClosedPhysicalRoot (Book)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
variable (routing : NativeQuotedRouting.Family q p D δ ε slot)
  (compare : DecidableLE ℝ)
local notation "H" => Handle q D
local notation "L" => raw q p D δ ε slot
local notation "T" => NativeRoles.table (geometry q p)
local notation "result" => run q p D δ ε slot routing compare
local notation "E" => Entry q p D δ ε slot routing
local notation "code_" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
local notation "Observation" => Seen q p D δ ε slot routing compare

variable {js : List (NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)}
  {start final_ : Book (Handle q D) (Handle q D)} {log : List (Entry q p D δ ε slot routing)}

theorem received (tr : NativeCappedRootAgenda.Trace (spec q p D δ ε slot routing) (L).seeds js start log final_)
    (ord : js.Pairwise (fun a b => a.original.id<b.original.id)) (o : ProxyCalendar.Offer) (sent : o∈final_.offers)
    {e : E} (found : e∈log) (early : o.sourceRoot<e.job.original.id) : o∈e.before.offers := by
  induction tr with
  | nil => contradiction
  | skip j cold tail ih => exact ih ord.tail sent found
  | step head tail ih =>
    rcases List.mem_cons.mp found with rfl|later
    · rcases (NativeCappedObserverTrace.extends_ tail (NativeQuotedObservations.origin q p D δ ε slot routing)).2 o sent with atHead|⟨other,seen,id⟩
      · exact ((e.segment.2.2 o atHead)).resolve_right early.ne
      · have registered := (NativeCappedObserverTrace.sublist tail).subset (List.mem_map_of_mem (f:=fun a=>a.job) seen)
        have after := (List.pairwise_cons.mp ord).1 other.job registered
        change e.job.original.id<other.job.original.id at after
        have named := other.job.named
        change o.sourceRoot=(other.job.root).val at id
        omega
    · exact ih ord.tail sent later

theorem actual (e : E) (opened : e∈(result).opened) (o : Offer) (sent : o∈e.after.offers)
    (b : H) (live : (L).placement.live b=true) (real : NativeBaseJobs.real T b.role=true)
    (home : o.targetRoot=(L).placement.root b) (address : o.destination=b.index.val)
    (forward : o.sourceRoot<(L).placement.root b) : ∃y : Observation b,y.record.1.key≤o.scalar := by
  have retained := (NativeCappedObserverTrace.contains (result).trace (NativeQuotedObservations.origin q p D δ ε slot routing) e opened).2.offer o sent
  obtain ⟨j,reg,atB,owns⟩ := NativeCappedMemoryForest.cover_real q p D δ ε slot b live real
  have hot : GraphForest.rootEnabled (L).seeds (result).book j.original.id=true :=
    (GraphActivation.enabled_iff ..).mpr (.inr ⟨o,retained,home.trans atB.symm,forward.trans_eq atB.symm⟩)
  obtain ⟨y⟩ := NativeQuotedObservations.seen q p D δ ε slot routing compare j reg b owns hot
  let r := y.root
  let compiled := code_ r.job r.listed
  let task := (NativeClockMemory.attach q p D compiled.geometry.reserve (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p))
    r.job (NativeClockMemory.positive q p D δ ε slot r.job r.listed)).original
  have prior : o∈r.before.offers := received q p D δ ε slot routing (result).trace (NativeCappedMemoryForest.registered_order ..) o retained y.opened
    (forward.trans_eq y.home.symm)
  have root : o.targetRoot=r.job.original.id := home.trans y.home.symm
  have addr : o.destination=(r.job.original.location.ports.template b).address := by rw [(L).templates r.job r.listed _];exact address
  have accepted : o∈r.before.offers.filter (fun z : Offer => z.targetRoot==task.location.ports.root) :=
    List.mem_filter.mpr ⟨prior,beq_iff_eq.mpr root⟩
  have quote : task.quote r.before b≤o.scalar := NativeCappedMemoryCross.opening_quote _ _ _ _ accepted addr
  exact ⟨y,(NativeQuotedForce.quote_upper y).trans quote⟩

end UndirectedSSSP.NativeQuotedCross
