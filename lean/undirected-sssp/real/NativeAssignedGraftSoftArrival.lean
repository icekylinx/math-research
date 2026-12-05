import NativeAssignedGraftExteriorRows
import NativeAssignedGraftSoftFloors
import NativeGraftSoftTargets
/-! Correctness with independently prepared certified root itineraries.

 A hard receiver reached from any legal exterior writer gets the exact
direct physical distance and fires at that distance. This permits
arbitrary soft-to-hard and repeated-body returns, with independent old
donor and launch lanes on the actual calibrated physical forest. -/
noncomputable section
set_option maxHeartbeats 3300000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedGraftSoftArrival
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
theorem delivery {pick : Address N→Fin K} (chosen : Chosen q limit pick) {u v : Fin N} (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v) (tight : label q u+((E).get i).weight=label q v)
    (outside : NativeBodyMemory.sameBody (G).owner.get u v=false) (j : Fin (G).bodyCount) (owned : (G).owner.get v=some j)
    {source : NativeRoles.Source N} (supply : Sender q limit routing compare pick u source)
    (eligible : source∈NativeRoles.externalSources T (P).guard u v ((E).get i).weight)
    (r : Role) (mode : r=.sentinel ∨ r=.early ∨ r=.late) (b : Handle q D) (role : b.role=⟨v,r⟩)
    (slot : old b.slot=pick (base ⟨v,r⟩)) (live : (L).placement.live b=true)
    (bound : NativeGraftExteriorGrants.Allowed q supply.mode (NativeRoles.attach E i u v edge source ⟨r,.write .direct⟩)
      (label q u) supply.seen.record.1.key) :
    ∃y : O b, y.record.1.key≤(label q v:ℝ)+(NativeRoles.phase T ⟨v,r⟩).offset ∧
      (∀ev : O b, (NativeSoftBudgets.classifier G (label q)).low v=false ∨ r=.late → ev.record.2.direct b=some (label q v)) := by
  let op := NativeRoles.attach E i u v edge source ⟨r,.write .direct⟩
  let msg := NativeRoles.attach E i u v edge source ⟨r,.scalar (NativeGraftSoftTargets.real mode)⟩
  let x := supply.seen
  have soft := NativeMemoryShort.owner_soft q P v j owned
  have boundary : NativeRoles.Boundary T u v := NativeRoles.boundary_of_apart T (by
    simp only [NativeRoles.table_read]
    intro eq
    exact (NativeGraftExteriorGrants.disjoint q outside j (eq.trans owned)) owned)
  have cmds := NativeGraftSoftTargets.pair mode
  have raw := NativeGraftSoftTargets.registered T (P).guard i edge boundary soft source eligible _ cmds.1
  have scalar := NativeGraftSoftTargets.registered T (P).guard i edge boundary soft source eligible _ cmds.2
  obtain ⟨wr,keptRaw,rwOp,rhead,sourceWrite,travel,rear⟩ := NativeAssignedGraftExteriorRows.actual q limit routing compare chosen i edge tight outside
    supply ⟨r,.write .direct⟩ raw b role slot live
  obtain ⟨st,keptScalar,sendOp,head,callback,_,_⟩ := NativeAssignedGraftExteriorRows.actual q limit routing compare chosen i edge tight outside
    supply ⟨r,.scalar (NativeGraftSoftTargets.real mode)⟩ scalar b role slot live
  have different : u≠v := fun eq=>(NativeGraftExteriorGrants.disjoint q outside j (eq ▸ owned)) owned
  have other : supply.handle≠b := by
    intro eq
    exact different (((congrArg Address.site supply.named).symm.trans (congrArg Copy.site eq)).trans (congrArg Address.site role))
  let cost := (NativeDelays.operation delta (P).guard T op).work
  let mv := Moved supply.mode ((T).get u).radius
  let fy := 2*epsilon*NativeBodyMemory.radius G v
  let fee := max cost (max mv fy)
  have rad : (((T).get v).radius:ℝ)=NativeBodyMemory.radius G v := by rw [NativeRoles.table_read];rfl
  have positive : 0≤cost := NativeDelays.row_work_nonneg delta.coe_nonneg (P).guard source.role r ((T).get u) ((T).get v)
    ((E).get i).weight (NativeDelays.cached_beta_nonneg G _)
  have nonneg : 0≤fee := positive.trans (le_max_left ..)
  have dist : (label q u:ℝ)+((E).get i).weight=(label q v:ℝ) := by exact_mod_cast tight
  let limitY := (label q v:ℝ)+(NativeRoles.phase T ⟨v,r⟩).offset
  have paid : x.record.1.key+fee≤limitY := by
    have funding := NativeGraftExteriorActiveFee.actual q supply.mode op supply.originRole mode j owned outside
      (label q u) x.record.1.key bound supply.hard
    change x.record.1.key+max cost (max mv (2*epsilon*((T).get v).radius))<(label q u:ℝ)+((E).get i).weight+_ at funding
    rw [rad,dist] at funding;exact funding.le
  have msgType : ∃h,st.op.effect=.scalar h := by rw [sendOp];exact ⟨_,rfl⟩
  obtain ⟨real,send⟩ := msgType
  have quoted : NativeCopiedProxyTimes.charge q P st (label q u)≤limitY := by rw [NativeCopiedProxyTimes.charge,sendOp];exact (congrArg (·+(NativeRoles.phase T ⟨v,r⟩).offset) dist).le
  obtain ⟨y,upper⟩ := NativePreparedQuotedWriters.actual q P D (cfg) routing compare x st keptScalar _ callback send
    (head ▸ other) fee nonneg (head ▸ travel) limitY quoted paid
  revert y;rw [head];intro y upper
  refine ⟨y,upper,?_⟩
  intro observed law
  have w := sourceWrite.written (cache:=T) (factor:=(P).guard) keptRaw (order:=.direct) (by rw [rwOp];rfl)
  rw [show wr.op.id=i from congrArg NativeRoles.Operation.id rwOp,tight,rhead] at w
  have vt : b.site=v := congrArg Address.site role
  rw [←vt] at w
  have read (f : ℝ) (nn : 0≤f) (paid : test f (clock supply.handle) (clock b)=true) (gap : x.record.1.key+f<observed.record.1.key) :
      observed.record.2.direct b=some (label q v) := by
    have seen := NativePreparedQuotedStrictReads.read q P D (cfg) routing compare x observed other f nn paid gap b .direct w
    change observed.record.2.direct b=some (label q b.site) at seen
    rwa [vt] at seen
  rcases law with high|late
  · have before := NativeGraftExteriorDirectOrder.first q supply.mode op supply.originRole j owned outside
      (label q u) x.record.1.key bound supply.hard
    change x.record.1.key+max cost (max mv (2*epsilon*((T).get v).radius))<(label q u:ℝ)+((E).get i).weight at before
    rw [rad,dist] at before
    exact read fee nonneg travel (before.trans_le (NativeAssignedGraftSoftFloors.high q limit routing compare v j owned high r mode b role observed))
  · have before := NativeGraftExteriorDirectOrder.rear q supply.mode op supply.originRole late j owned different outside
      (label q u) x.record.1.key bound supply.hard
    change x.record.1.key+max cost mv<(label q u:ℝ)+((E).get i).weight-((T).get v).radius+16*((T).get v).envelope.beta at before
    rw [dist] at before
    exact read (max cost mv) (positive.trans (le_max_left ..)) (rear (late ▸ rfl))
      (before.trans_le (NativeAssignedGraftSoftFloors.late q limit routing compare v b (late ▸ role) observed))

theorem actual {pick : Address N→Fin K} (chosen : Chosen q limit pick) {u v : Fin N} (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v) (tight : label q u+((E).get i).weight=label q v)
    (outside : NativeBodyMemory.sameBody (G).owner.get u v=false) (j : Fin (G).bodyCount) (owned : (G).owner.get v=some j)
    {source : NativeRoles.Source N} (supply : Sender q limit routing compare pick u source)
    (eligible : source∈NativeRoles.externalSources T (P).guard u v ((E).get i).weight)
    (r : Role) (mode : r=.sentinel ∨ r=.early ∨ r=.late) (b : Handle q D) (role : b.role=⟨v,r⟩)
    (slot : old b.slot=pick (base ⟨v,r⟩)) (live : (L).placement.live b=true)
    (bound : NativeGraftExteriorGrants.Allowed q supply.mode (NativeRoles.attach E i u v edge source ⟨r,.write .direct⟩)
      (label q u) supply.seen.record.1.key) :
    ∃y : O b, y.record.1.key≤(label q v:ℝ)+(NativeRoles.phase T ⟨v,r⟩).offset ∧
      ((NativeSoftBudgets.classifier G (label q)).low v=false ∨ r=.late→y.record.2.direct b=some (label q v)) := by
  obtain ⟨ev,upper,all⟩ := delivery q limit routing compare chosen i edge tight outside j owned supply eligible r mode b role slot live bound
  exact ⟨ev,upper,all ev⟩

end UndirectedSSSP.NativeAssignedGraftSoftArrival
