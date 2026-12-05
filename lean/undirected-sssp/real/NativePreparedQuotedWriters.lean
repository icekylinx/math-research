import NativePreparedQuotedRouting
import NativePreparedQuotedPurchase
import NativePreparedQuotedScalarFlow
/-! Correctness with independently prepared certified root itineraries.

 Literal direct, terminal, and once-only writes of the compiled
capped forest transfer the actual donor scalar to a real receiver. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2300000
namespace UndirectedSSSP.NativePreparedQuotedWriters
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativePreparedQuotedEntries (Entry)
open NativePreparedQuotedObservations (Seen)
open NativePreparedQuotedAgenda (run)
open NativePreparedQuotedLayout (raw)
open NativeOldRegistration (test)
open ProxyCalendar.ObservedForest (barrier)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (cfg : NativePreparedQuotedLayout.Configuration q p D)
variable (routing : NativePreparedQuotedRouting.Family q p D cfg)
local notation "H" => Handle q D
local notation "L" => raw q p D cfg
local notation "T" => NativeRoles.table (geometry q p)
local notation "point" => cfg.family.clock
local notation "E" => Entry q p D cfg routing
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

open NativeCopiedReceipts (Callback compiled)
open NativeCopiedRows (Copy Registered)
open NativeMemoryOperating (currentRow)
open NativeCopiedProxyTimes (charge)
open NativeCopiedReadyRows (Scope proxy)
variable (compare : DecidableLE ℝ)
local notation "O" => Seen q p D cfg routing compare
local notation "ops" => NativeRoles.operations (HardeningPipeline.edges q.numerical) T p.guard
local notation "kept" => NativeCopiedRows.register ops (L).placement (L).permits
local notation "goal" => NativeCopiedRows.fire T (L).placement

theorem actual {a : H} (x : O a) (r : currentRow q D) (reg : r∈kept) (z : ℝ≥0)
    (cb : Callback (L).placement r x.record z) {real : r.op.head.role.real=true} (effect : r.op.effect=.scalar real)
    (apart : a≠r.head) (fee : ℝ) (nn : 0≤fee) (clock : test fee (point a) (point r.head)=true)
    (limit : ℝ) (value : charge q p r z≤limit) (paid : x.record.1.key+fee≤limit) :
    ∃y : O r.head,y.record.1.key≤limit := by
  let batch := fun source : PhysicalBusiness.Donor =>
    (⟨r.tail,source,[r.business T (L).placement]⟩ : PhysicalBusiness.Batch (OriginalRows.graph (HardeningPipeline.edges q.numerical)) Copy.site)
  have emitted : ∃source,r.batch T (L).placement=some (batch source) ∧ BodyAssembly.SnapshotDonor (batch source) x.record z := by
    cases cb with
    | direct a dispatch on fired read =>
      exact ⟨.direct x.record.1.address,by simp [Registered.batch,dispatch,on,fired,batch],.inl ⟨rfl,read⟩⟩
    | terminal a dispatch on fired read =>
      exact ⟨.terminal x.record.1.address,by simp [Registered.batch,dispatch,on,fired,batch],.inr ⟨rfl,read⟩⟩
  obtain ⟨src,built,fromBank⟩ := emitted
  have keptBatch := NativeCopiedRows.compiled_emit T p.guard (L).placement (L).permits reg built
  have effects := x.root.effects
  have out := effects.issued x.sample x.archived (batch src) keptBatch z fromBank.fixed (r.business T (L).placement)
    (List.mem_singleton_self _) (goal r.head) (charge q p r z) (by simp [RegisteredReceivers.intended,Registered.business,effect,charge])
  obtain ⟨number,_,on,_,_⟩ := (NativeCopiedRows.register_exact ..).mp reg
  have role := (NativeRoles.operations_roles T p.guard (List.fst_mem_of_mem_zipIdx number)).2.1
  have realHead : NativeBaseJobs.real T r.head.role=true := Bool.and_eq_true_iff.mpr
    ⟨real,List.contains_iff_mem.mpr ((NativeRoles.ticket_iff ..).mp role)⟩
  exact NativePreparedQuotedScalarFlow.actual q p D cfg routing compare x r.head apart on realHead x.sample x.archived le_rfl
    x.root_id _ out fee nn clock limit value paid

theorem ready {a : H} (x : O a) (r : currentRow q D) (reg : r∈kept) (dispatch : r.op.dispatch=.ready)
    (live : (L).placement.live (proxy r)=true) (scope : Scope T (L).placement a r) (z : ℝ≥0)
    (bank : x.record.2.bank.done r.tail=some z) {real : r.op.head.role.real=true} (effect : r.op.effect=.scalar real)
    (apart : a≠r.head) (fee : ℝ) (nn : 0≤fee) (clock : test fee (point a) (point r.head)=true)
    (limit : ℝ) (value : charge q p r z≤limit) (paid : x.record.1.key+fee≤limit) :
    ∃y : O r.head,y.record.1.key≤limit := by
  obtain ⟨past,found,earlier,home,_,sent⟩ := NativePreparedQuotedPurchase.earlier q p D cfg routing compare x r reg dispatch live scope z bank effect
  obtain ⟨number,_,on,_,_⟩ := (NativeCopiedRows.register_exact ..).mp reg
  have role := (NativeRoles.operations_roles T p.guard (List.fst_mem_of_mem_zipIdx number)).2.1
  have realHead : NativeBaseJobs.real T r.head.role=true := Bool.and_eq_true_iff.mpr
    ⟨real,List.contains_iff_mem.mpr ((NativeRoles.ticket_iff ..).mp role)⟩
  exact NativePreparedQuotedScalarFlow.actual q p D cfg routing compare x r.head apart on realHead past found earlier home _ sent fee nn clock limit value paid

end UndirectedSSSP.NativePreparedQuotedWriters
