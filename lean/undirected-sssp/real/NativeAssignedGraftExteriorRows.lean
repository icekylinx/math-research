import NativeAssignedGraftHardArrival
import NativeMemoryHeadLanes
import NativeGraftExteriorDirectOrder
/-! Correctness with independently prepared certified root itineraries.

 A hard receiver reached from any legal exterior writer gets the exact
direct physical distance and fires at that distance. This permits
arbitrary soft-to-hard and repeated-body returns, with independent old
donor and launch lanes on the actual calibrated physical forest. -/
noncomputable section
set_option maxHeartbeats 3300000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedGraftExteriorRows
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
theorem actual {pick : Address N→Fin K} (chosen : Chosen q limit pick) {u v : Fin N} (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v) (tight : label q u+((E).get i).weight=label q v)
    (outside : NativeBodyMemory.sameBody (G).owner.get u v=false)
    {source : NativeRoles.Source N} (supply : Sender q limit routing compare pick u source) (to_ : NativeRoles.Target)
    (gen : NativeRoles.attach E i u v edge source to_∈NativeRoles.operations E T (P).guard)
    (b : Handle q D) (role : b.role=⟨v,to_.role⟩) (slot : old b.slot=pick (base ⟨v,to_.role⟩)) (on : (L).placement.live b=true) :
    let op := NativeRoles.attach E i u v edge source to_
    let cost := (NativeDelays.operation delta (P).guard T op).work
    let amt := Moved supply.mode ((T).get u).radius
    let height := 2*epsilon*NativeBodyMemory.radius G v
    ∃r : currentRow q D,r∈kept ∧ r.op=op ∧ r.head=b ∧ Callback (L).placement r supply.seen.record (label q u) ∧
      test (max cost (max amt height)) (clock supply.handle) (clock b)=true ∧
      (NativeMemoryTargets.direction to_.role=some false → test (max cost amt) (clock supply.handle) (clock b)=true) := by
  intro op cost amt height
  let a := supply.handle
  obtain ⟨id,number⟩ := NativeBaseHardPaths.numbered gen
  obtain ⟨r,stored,kind,tail,dest,cb,_⟩ := NativeAssignedGraftEmitter.installed q limit chosen id op ⟨number,tight⟩ supply.path outside
    supply.ticket a supply.seen.record supply.seen.address.symm supply.token supply.issued supply.launch supply.live
    ((NativeMemoryJobs.roster_exact q P D _).mp supply.roster).2 _ supply.used
  let z := NativeMemoryHeadLanes.retarget r b
  have head : z.head=b := by cases b with | mk name k => exact congrArg (fun t => Copy.mk t k) ((congrArg NativeRoles.Operation.head kind).trans role.symm)
  have oldHead : old b.slot=old r.toSlot := by
    change old b.slot=old r.head.slot
    rw [dest];exact slot.trans (NativeMemoryCopies.old_pack ..).symm
  have keptOld := NativeMemoryHeadLanes.stored q P D delta epsilon 0 r
    ((NativeAssignedGraftEmitter.registered q limit r).mp stored) b
    (role.trans (congrArg NativeRoles.Operation.head kind).symm) oldHead on
  have keptZ := (NativeAssignedGraftEmitter.registered q limit z).mpr keptOld
  have left : base a.role=base z.tail.role := by
    change base a.role=base r.tail.role
    rw [tail,supply.token,supply.named];cases source with | mk name k => cases name <;> rfl
  have oldSlot : old a.slot=old z.tail.slot := by change old a.slot=old r.tail.slot;rw [tail,supply.launch,supply.issued]
  have srcHeight : ((ptr) a).position.container.height≤amt :=
    NativeAssignedGraftEntryPayment.height q limit supply.mode ⟨u,source.role⟩ a supply.named supply.originRole
  have dstHeight : ((ptr) z.head).position.container.height≤height := by
    have site : z.head.site=v := (congrArg Copy.site head).trans (congrArg Address.site role)
    have lim := NativeAssignedMountedMotion.amount q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon (by norm_num [epsilon]) z.head
    rw [site] at lim;exact lim
  have price : z.op=op := kind
  have fixed := NativeAssignedMountedAliasMotion.actual q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon z keptZ a left oldSlot amt height srcHeight dstHeight
  rw [price,head] at fixed
  refine ⟨z,keptZ,price,head,NativeMemoryHeadLanes.callback b (L).placement _ _ cb,fixed,?_⟩
  intro rear
  have active : NativeMemoryTargets.direction z.head.role.role=some false := by rw [head,role];exact rear
  have motion := NativeAssignedMountedExteriorMotion.actual q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon z keptZ a left oldSlot active amt srcHeight
  rw [price,head] at motion;exact motion

end UndirectedSSSP.NativeAssignedGraftExteriorRows
