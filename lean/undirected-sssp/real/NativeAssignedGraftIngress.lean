import NativeAssignedGraftExteriorRows
import NativeAssignedGraftEntryPayment
import NativeGraftSoftTargets
/-! Correctness with independently prepared certified root itineraries.

 The same exterior predecessor both records the original entry for
output recovery and starts the protected passive path at the native I ticket. -/
noncomputable section
set_option maxHeartbeats 3300000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedGraftIngress
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (Handle capacity roster)
open NativeCopiedRows (Copy)
open NativeCopiedBoundary (label)
open NativeMemoryProgram (program)
open NativePreparedQuotedObservations (Seen)
open NativeGraftHardArrival (PhysicalSender nonnegative)
open NativeCopiedReceipts (compiled Callback)
open NativeMemoryOperating (currentRow pointer)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeAssignedGraftChoice (Chosen actual)
open NativeGraftExteriorFees (Mode Donor Moved)
open NativeOldRegistration (base test)
open NativeRoles (Address Role)
open NativeFiberSelectedPaths (active path)
open NativeMemoryCopies (old)
open OriginalOutput (Incident)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "D" => NativeAssignedGraftChoice.forest q limit
local notation "cfg" => NativeAssignedGraftChoice.configuration q limit
local notation "inside" => NativeAssignedMountedRows.mounted_root (NativeMemoryGraft.prices q delta) (NativeGraftedClocks.run q limit delta) positive
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok N
local notation "ptr" => NativeAssignedMountedMotion.pointer q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon
variable (routing : NativeAssignedGraftChoice.Routing q limit)
local notation "K" => capacity q D
local notation "L" => NativeAssignedGraftChoice.layout q limit
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "clock" => (cfg).family.clock
local notation "kept" => NativeCopiedRows.register (NativeRoles.operations E T (P).guard) (L).placement (L).permits

open NativeAssignedGraftHardArrival (Sender)
variable (compare : DecidableLE ℝ)
local notation "O" => Seen q P D (cfg) routing compare
private theorem observed {p : NativeGroupedSolve.Parameters} {f : NativeMemoryJobs.Forest N}
    {config : NativePreparedQuotedLayout.Configuration q p f} {routes : NativePreparedQuotedRouting.Family q p f config}
    (order : DecidableLE ℝ) {a t : Handle q f} (event : Seen q p f config routes order a)
    {value : ℝ≥0} (write : DirectReceipts.Written (compiled (NativePreparedQuotedLayout.raw q p f config)) event.record t .exterior value) :
    NativeCopiedReceipts.Observed (compiled (NativePreparedQuotedLayout.raw q p f config)) (NativePreparedQuotedAgenda.run q p f config routes order).book t .exterior value :=
  ⟨event.record,event.logged.sample,write⟩

theorem entry {pick : Address N→Fin K} (chosen : Chosen q limit pick) {u v : Fin N} (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v) (tight : label q u+((E).get i).weight=label q v)
    (outside : NativeBodyMemory.sameBody (G).owner.get u v=false) (j : Fin (G).bodyCount) (owned : (G).owner.get v=some j)
    {source : NativeRoles.Source N} (supply : Sender q limit routing compare pick u source)
    (eligible : source∈NativeRoles.externalSources T (P).guard u v ((E).get i).weight)
    (bound : NativeGraftExteriorGrants.Allowed q supply.mode (NativeRoles.attach E i u v edge source ⟨.entry,.write .receipt⟩)
      (label q u) supply.seen.record.1.key) : NativeAssignedGraftEntryPayment.Received q limit routing compare pick v := by
  let op := NativeRoles.attach E i u v edge source ⟨.entry,.write .receipt⟩
  have soft := NativeMemoryShort.owner_soft q P v j owned
  have boundary : NativeRoles.Boundary T u v := NativeRoles.boundary_of_apart T (by
    simp only [NativeRoles.table_read]
    intro eq
    exact (NativeGraftExteriorGrants.disjoint q outside j (eq.trans owned)) owned)
  have reg : op∈NativeRoles.operations E T (P).guard := NativeGraftSoftTargets.registered T (P).guard i edge boundary soft
    source eligible _ (by simp [NativeGraftSoftTargets.outputs])
  obtain ⟨id,num⟩ := NativeBaseHardPaths.numbered reg
  exact NativeAssignedGraftEntryPayment.pay q limit routing compare chosen supply.mode id op ⟨num,tight⟩ supply.path
    outside supply.originRole rfl rfl j owned supply.ticket supply.handle supply.seen supply.token supply.named
    supply.issued supply.launch supply.live supply.roster supply.used bound supply.hard

theorem exterior {pick : Address N→Fin K} (chosen : Chosen q limit pick) {u v : Fin N} (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v) (tight : label q u+((E).get i).weight=label q v)
    (outside : NativeBodyMemory.sameBody (G).owner.get u v=false) (j : Fin (G).bodyCount) (owned : (G).owner.get v=some j)
    {source : NativeRoles.Source N} (supply : Sender q limit routing compare pick u source)
    (eligible : source∈NativeRoles.externalSources T (P).guard u v ((E).get i).weight)
    : NativeCopiedReceipts.Observed (compiled L) (NativePreparedQuotedAgenda.run q P D (cfg) routing compare).book
        (NativeAssignedGraftChoice.actual q limit pick ⟨v,.entry⟩) .exterior (label q v) := by
  let entry := NativeAssignedGraftChoice.actual q limit pick ⟨v,.entry⟩
  let exterior := NativeRoles.attach E i u v edge source ⟨.entry,.write .exterior⟩
  have soft := NativeMemoryShort.owner_soft q P v j owned
  have boundary : NativeRoles.Boundary T u v := NativeRoles.boundary_of_apart T (by
    simp only [NativeRoles.table_read]
    intro eq
    exact (NativeGraftExteriorGrants.disjoint q outside j (eq.trans owned)) owned)
  have ext : exterior∈NativeRoles.operations E T (P).guard := NativeGraftSoftTargets.registered T (P).guard i edge boundary soft
    source eligible _ (by simp [NativeGraftSoftTargets.outputs])
  obtain ⟨row,stored,kind,dest,emit,_,_⟩ := NativeAssignedGraftExteriorRows.actual q limit routing compare chosen i edge tight outside
    supply ⟨.entry,.write .exterior⟩ ext entry rfl (NativeMemoryCopies.old_pack ..) (NativeAssignedGraftChoice.live q limit chosen _)
  have write := emit.written (cache:=T) (factor:=(P).guard) stored (order:=.exterior) (by rw [kind];rfl)
  rw [show row.op.id=i from congrArg NativeRoles.Operation.id kind,tight,dest] at write
  exact observed q compare supply.seen write

theorem actual {pick : Address N→Fin K} (chosen : Chosen q limit pick) {u v : Fin N} (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v) (tight : label q u+((E).get i).weight=label q v)
    (outside : NativeBodyMemory.sameBody (G).owner.get u v=false) (j : Fin (G).bodyCount) (owned : (G).owner.get v=some j)
    {source : NativeRoles.Source N} (supply : Sender q limit routing compare pick u source)
    (eligible : source∈NativeRoles.externalSources T (P).guard u v ((E).get i).weight)
    (bound : NativeGraftExteriorGrants.Allowed q supply.mode (NativeRoles.attach E i u v edge source ⟨.entry,.write .receipt⟩)
      (label q u) supply.seen.record.1.key) :
    let entry := NativeAssignedGraftChoice.actual q limit pick ⟨v,.entry⟩
    NativeAssignedGraftEntryPayment.Received q limit routing compare pick v ∧
      NativeCopiedReceipts.Observed (compiled L) (NativePreparedQuotedAgenda.run q P D (cfg) routing compare).book
        entry .exterior (label q v) := by
  intro ticket
  exact ⟨entry q limit routing compare chosen i edge tight outside j owned supply eligible bound,
    exterior q limit routing compare chosen i edge tight outside j owned supply eligible⟩

end UndirectedSSSP.NativeAssignedGraftIngress
