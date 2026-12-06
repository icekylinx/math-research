import NativeCappedMemoryAdmission
import NativeCappedMemoryDeadlines
import NativeCopiedProxyTimes

/-! An actual emitted offer to a later capped root activates its real
receiver. Its archived scalar bounds both the opening and the receiver's
physical key, including tickets reached after a capped restart. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeCappedMemoryCross
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (micro raw)
open NativeCappedMemoryForest (run Entry Seen)
open ProxyCalendar (Offer)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
  (compare : DecidableLE ℝ)
local notation "H" => Handle q D
local notation "L" => raw q p D δ ε slot
local notation "T" => NativeRoles.table (geometry q p)
local notation "result" => run q p D δ ε slot compare
local notation "E" => Entry q p D δ ε slot
local notation "code_" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
local notation "Observation" => Seen q p D δ ε slot compare

theorem opening_quote (address : Nat) (forcing : ℝ) (archive : List Offer) (o : Offer)
    (inside : o ∈ archive) (atHead : o.destination = address) : ScalarExecution.current address forcing archive ≤ o.scalar := by
  induction archive with
  | nil => contradiction
  | cons first tail ih =>
    rw [ScalarExecution.current]
    rcases List.mem_cons.mp inside with rfl | old
    · rw [ite_eq_left atHead]
      exact min_le_left _ _
    · split
      · exact (min_le_right _ _).trans (ih old)
      · exact ih old

theorem actual (e : E) (opened : e∈(result).opened) (o : Offer) (sent : o∈e.after.offers)
    (b : H) (live : (L).placement.live b=true) (real : NativeBaseJobs.real T b.role=true)
    (home : o.targetRoot=(L).placement.root b) (address : o.destination=b.index.val)
    (forward : o.sourceRoot<(L).placement.root b) : ∃y : Observation b,y.record.1.key≤o.scalar := by
  have retained := ((result).trace.contains e opened).2.offer o sent
  obtain ⟨j,reg,atB,owns⟩ := NativeCappedMemoryForest.cover_real q p D δ ε slot b live real
  have hot : GraphForest.rootEnabled (L).seeds (result).book j.original.id=true :=
    (GraphActivation.enabled_iff ..).mpr (.inr ⟨o,retained,home.trans atB.symm,forward.trans_eq atB.symm⟩)
  obtain ⟨y⟩ := NativeCappedMemoryForest.seen q p D δ ε slot compare j reg b owns hot
  let r := y.root
  let compiled := code_ r.job r.listed
  let task := (NativeClockMemory.attach q p D compiled.geometry.reserve (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p))
    r.job (NativeClockMemory.positive q p D δ ε slot r.job r.listed)).original
  have prior : o∈r.before.offers := (result).trace.received (NativeCappedMemoryForest.registered_order ..) o retained y.opened
    (forward.trans_eq y.home.symm)
  have root : o.targetRoot=r.job.original.id := home.trans y.home.symm
  have addr : o.destination=(r.job.original.location.ports.template b).address := by rw [(L).templates r.job r.listed _];exact address
  have accepted : o∈r.before.offers.filter (fun z : Offer => z.targetRoot==task.location.ports.root) :=
    List.mem_filter.mpr ⟨prior,beq_iff_eq.mpr root⟩
  have quote : task.quote r.before b≤o.scalar := opening_quote _ _ _ _ accepted addr
  have owned : task.handles.Owns b := task.owns y.sample.reading.address b (y.logged.assigned.trans (congrArg some y.handle))
  have low := (ArchiveRoot.inside task.handles (task.quote r.before) b owned).1.trans quote
  have clocked := (result).trace.clocked_before (by intro z impossible;cases impossible) y.opened
  have dated := (clocked o prior).trans_le (r.serial y.sample y.archived).1
  have after := r.segment.2.1.offer o prior
  have bound := NativeCappedMemoryDeadlines.received_bound q p D δ ε slot r.job r.listed r.before
  dsimp only at bound
  rw [←r.entered] at bound
  have paid := bound y.sample y.archived o after dated root (address.trans y.address.symm)
  exact ⟨y,paid.trans (max_le low le_rfl)⟩

end UndirectedSSSP.NativeCappedMemoryCross
