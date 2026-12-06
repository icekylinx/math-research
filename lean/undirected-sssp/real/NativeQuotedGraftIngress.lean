import NativeQuotedRouting
import NativeQuotedGraftExteriorRows
import NativeQuotedGraftEntryPayment
import NativeGraftSoftTargets
/-! Correctness with independently prepared certified root itineraries.

 The same exterior predecessor both records the original entry for
output recovery and starts the protected passive path at the native I ticket. -/
noncomputable section
set_option maxHeartbeats 3300000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeQuotedGraftIngress
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (Handle capacity roster)
open NativeCopiedRows (Copy)
open NativeCopiedBoundary (label)
open NativeMemoryProgram (program)
open NativeQuotedObservations (Seen)
open NativeGraftHardArrival (PhysicalSender nonnegative)
open NativeCopiedReceipts (compiled Callback)
open NativeMemoryOperating (currentRow pointer)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeGraftLowClocks (Chosen actual)
open NativeGraftExteriorFees (Mode Donor Moved)
open NativeOldRegistration (base test)
open NativeRoles (Address Role)
open NativeFiberSelectedPaths (active path)
open NativeMemoryCopies (old)
open OriginalOutput (Incident)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : NativeGraftWords.ServiceForest)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "D" => NativeGraftWords.forest q limit delta positive
variable (routing : NativeQuotedRouting.Family q (NativeRadialCompiler.parameters q.addresses.size)
  (NativeGraftWords.forest q limit delta positive) delta epsilon 0)
local notation "K" => capacity q D
local notation "L" => program q P D delta epsilon 0
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "clock" => NativeMemoryJobs.clock q P D delta epsilon (NativeMemoryRegistration.micro q)
local notation "kept" => NativeCopiedRows.register (NativeRoles.operations E T (P).guard) (L).placement (L).permits

open NativeQuotedGraftHardArrival (Sender)
variable (compare : DecidableLE ℝ)
local notation "O" => Seen q P D delta epsilon 0 routing compare
private theorem observed {p : NativeGroupedSolve.Parameters} {f : NativeMemoryJobs.Forest N} {δ ε : ℝ}
    {slot : Fin (capacity q f)} {routes : NativeQuotedRouting.Family q p f δ ε slot}
    (order : DecidableLE ℝ) {a t : Handle q f} (event : Seen q p f δ ε slot routes order a)
    {value : ℝ≥0} (write : DirectReceipts.Written (compiled (program q p f δ ε slot)) event.record t .exterior value) :
    NativeCopiedReceipts.Observed (compiled (program q p f δ ε slot)) (NativeQuotedForestAgenda.run q p f δ ε slot routes order).book t .exterior value :=
  ⟨event.record,event.logged.sample,write⟩

theorem entry {pick : Address N→Fin K} (chosen : Chosen q limit pick) {u v : Fin N} (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v) (tight : label q u+((E).get i).weight=label q v)
    (outside : NativeBodyMemory.sameBody (G).owner.get u v=false) (j : Fin (G).bodyCount) (owned : (G).owner.get v=some j)
    {source : NativeRoles.Source N} (supply : Sender q limit routing compare pick u source)
    (eligible : source∈NativeRoles.externalSources T (P).guard u v ((E).get i).weight)
    (bound : NativeGraftExteriorGrants.Allowed q supply.mode (NativeRoles.attach E i u v edge source ⟨.entry,.write .receipt⟩)
      (label q u) supply.seen.record.1.key) : NativeQuotedGraftEntryPayment.Received q limit routing compare pick v := by
  let op := NativeRoles.attach E i u v edge source ⟨.entry,.write .receipt⟩
  have soft := NativeMemoryShort.owner_soft q P v j owned
  have boundary : NativeRoles.Boundary T u v := NativeRoles.boundary_of_apart T (by
    simp only [NativeRoles.table_read]
    intro eq
    exact (NativeGraftExteriorGrants.disjoint q outside j (eq.trans owned)) owned)
  have reg : op∈NativeRoles.operations E T (P).guard := NativeGraftSoftTargets.registered T (P).guard i edge boundary soft
    source eligible _ (by simp [NativeGraftSoftTargets.outputs])
  obtain ⟨id,num⟩ := NativeBaseHardPaths.numbered reg
  exact NativeQuotedGraftEntryPayment.pay q limit routing compare chosen supply.mode id op ⟨num,tight⟩ supply.path
    outside supply.originRole rfl rfl j owned supply.ticket supply.handle supply.seen supply.token supply.named
    supply.issued supply.launch supply.live supply.roster supply.used bound supply.hard

theorem exterior {pick : Address N→Fin K} (chosen : Chosen q limit pick) {u v : Fin N} (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v) (tight : label q u+((E).get i).weight=label q v)
    (outside : NativeBodyMemory.sameBody (G).owner.get u v=false) (j : Fin (G).bodyCount) (owned : (G).owner.get v=some j)
    {source : NativeRoles.Source N} (supply : Sender q limit routing compare pick u source)
    (eligible : source∈NativeRoles.externalSources T (P).guard u v ((E).get i).weight)
    : NativeCopiedReceipts.Observed (compiled L) (NativeQuotedForestAgenda.run q P D delta epsilon 0 routing compare).book
        (NativeGraftLowClocks.actual q limit pick ⟨v,.entry⟩) .exterior (label q v) := by
  let entry := NativeGraftLowClocks.actual q limit pick ⟨v,.entry⟩
  let exterior := NativeRoles.attach E i u v edge source ⟨.entry,.write .exterior⟩
  have soft := NativeMemoryShort.owner_soft q P v j owned
  have boundary : NativeRoles.Boundary T u v := NativeRoles.boundary_of_apart T (by
    simp only [NativeRoles.table_read]
    intro eq
    exact (NativeGraftExteriorGrants.disjoint q outside j (eq.trans owned)) owned)
  have ext : exterior∈NativeRoles.operations E T (P).guard := NativeGraftSoftTargets.registered T (P).guard i edge boundary soft
    source eligible _ (by simp [NativeGraftSoftTargets.outputs])
  obtain ⟨row,stored,kind,dest,emit,_,_⟩ := NativeQuotedGraftExteriorRows.actual q limit routing compare chosen i edge tight outside
    supply ⟨.entry,.write .exterior⟩ ext entry rfl (NativeMemoryCopies.old_pack ..) (NativeGraftLowClocks.live q limit chosen _)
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
    let entry := NativeGraftLowClocks.actual q limit pick ⟨v,.entry⟩
    NativeQuotedGraftEntryPayment.Received q limit routing compare pick v ∧
      NativeCopiedReceipts.Observed (compiled L) (NativeQuotedForestAgenda.run q P D delta epsilon 0 routing compare).book
        entry .exterior (label q v) := by
  intro ticket
  exact ⟨entry q limit routing compare chosen i edge tight outside j owned supply eligible bound,
    exterior q limit routing compare chosen i edge tight outside j owned supply eligible⟩

end UndirectedSSSP.NativeQuotedGraftIngress
