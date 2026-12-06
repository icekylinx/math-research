import NativePreparedQuotedRouting
import NativePreparedQuotedForce
import NativePreparedQuotedOrder
import NativeCappedMemoryCross
import NativeCopiedProxyTimes

/-! Correctness with independently prepared certified root itineraries.

 An actual emitted offer to a later capped root activates its real
receiver. Its archived scalar bounds both the opening and the receiver's
physical key, including tickets reached after a capped restart. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativePreparedQuotedCross
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativePreparedQuotedLayout (raw)
open NativePreparedQuotedAgenda (run spec)
open NativePreparedQuotedEntries (Entry)
open NativePreparedQuotedObservations (Seen)
open ProxyCalendar (Offer)
open ClosedPhysicalRoot (Book)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (cfg : NativePreparedQuotedLayout.Configuration q p D)
variable (routing : NativePreparedQuotedRouting.Family q p D cfg)
  (compare : DecidableLE ℝ)
local notation "H" => Handle q D
local notation "L" => raw q p D cfg
local notation "T" => NativeRoles.table (geometry q p)
local notation "result" => run q p D cfg routing compare
local notation "E" => Entry q p D cfg routing
local notation "Observation" => Seen q p D cfg routing compare

variable {js : List (NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)}
  {start final_ : Book (Handle q D) (Handle q D)} {log : List (Entry q p D cfg routing)}

theorem received (tr : NativeCappedRootAgenda.Trace (spec q p D cfg routing) (L).seeds js start log final_)
    (ord : js.Pairwise (fun a b => a.original.id<b.original.id)) (o : ProxyCalendar.Offer) (sent : o∈final_.offers)
    {e : E} (found : e∈log) (early : o.sourceRoot<e.job.original.id) : o∈e.before.offers := by
  induction tr with
  | nil => contradiction
  | skip j cold tail ih => exact ih ord.tail sent found
  | step head tail ih =>
    rcases List.mem_cons.mp found with rfl|later
    · rcases (NativeCappedObserverTrace.extends_ tail (NativePreparedQuotedObservations.origin q p D cfg routing)).2 o sent with atHead|⟨other,seen,id⟩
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
  have retained := (NativeCappedObserverTrace.contains (result).trace (NativePreparedQuotedObservations.origin q p D cfg routing) e opened).2.offer o sent
  obtain ⟨j,reg,atB,owns⟩ := NativePreparedQuotedLayout.cover_real q p D cfg b live real
  have hot : GraphForest.rootEnabled (L).seeds (result).book j.original.id=true :=
    (GraphActivation.enabled_iff ..).mpr (.inr ⟨o,retained,home.trans atB.symm,forward.trans_eq atB.symm⟩)
  obtain ⟨y⟩ := NativePreparedQuotedObservations.seen q p D cfg routing compare j reg b owns hot
  let r := y.root
  let reserve := NativePhysicalReserveTable.reserve
    (fun a b => (routing r.job r.listed a b).leg)
    r.job.original.tree r.job.original.location.handle
  let task := NativePreparedQuotedLayout.task q p D cfg r.job r.listed reserve
  have prior : o∈r.before.offers := received q p D cfg routing (result).trace (NativePreparedQuotedLayout.registered_order ..) o retained y.opened
    (forward.trans_eq y.home.symm)
  have root : o.targetRoot=r.job.original.id := home.trans y.home.symm
  have addr : o.destination=(r.job.original.location.ports.template b).address := by rw [(L).templates r.job r.listed _];exact address
  have accepted : o∈r.before.offers.filter (fun z : Offer => z.targetRoot==task.location.ports.root) :=
    List.mem_filter.mpr ⟨prior,beq_iff_eq.mpr root⟩
  have quote : task.quote r.before b≤o.scalar := NativeCappedMemoryCross.opening_quote _ _ _ _ accepted addr
  exact ⟨y,(NativePreparedQuotedForce.quote_upper y).trans quote⟩

end UndirectedSSSP.NativePreparedQuotedCross
