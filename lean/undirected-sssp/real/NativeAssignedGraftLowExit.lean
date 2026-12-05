import NativeAssignedGraftExteriorRows
import NativeAssignedGraftLaneWrites
import NativeAssignedGraftActiveCharge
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
namespace UndirectedSSSP.NativeAssignedGraftLowExit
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
theorem phase (v : Fin N) (j : Fin (G).bodyCount) (owned : (G).owner.get v=some j)
    (r : Role) (mode : r=.sentinel ∨ r=.early ∨ r=.late) :
    NativeSoftBudgets.sentinelLimit G (label q) v≤(label q v:ℝ)+(NativeRoles.phase T ⟨v,r⟩).offset := by
  have upper := NativeShellBudgets.geometry_envelope_bounds (NativeGroupedSolve.prepared q P) (NativeGroupedSolve.positive q)
    (P).blockPositive (P).half (P).halfPositive (P).candidate (P).comparable (P).guard 1048576 (P).floor
    (by intro u;simp [NativeRadialCompiler.parameters];norm_num) (by norm_num) v (NativeRadialCompiler.guard_constants q) j owned
  have B : 8*((T).get v).envelope.beta≤((T).get v).envelope.b.eval := upper.2.2.2.1
  have nn := NativeDelays.cached_beta_nonneg G v
  rcases mode with rfl|rfl|rfl
  · exact le_rfl
  · change _+(((T).get v).radius-((T).get v).envelope.b.eval)≤_+(((T).get v).radius-8*((T).get v).envelope.beta);linarith
  · change _+(((T).get v).radius-((T).get v).envelope.b.eval)≤_+(((T).get v).radius+16*((T).get v).envelope.beta);linarith

theorem actual {pick : Address N→Fin K} (chosen : Chosen q limit pick) {u v : Fin N} (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v) (tight : label q u+((E).get i).weight=label q v)
    (j : Fin (G).bodyCount) (ox : (G).owner.get u=some j) (oy : (G).owner.get v=some j)
    {source : NativeRoles.Source N} (supply : Sender q limit routing compare pick u source)
    (src : source∈NativeGraftInteriorOperations.sources u) (key : supply.seen.record.1.key≤NativeSoftBudgets.lowLimit G (label q) u)
    (r : Role) (mode : r=.sentinel ∨ r=.early ∨ r=.late) (b : Handle q D) (role : b.role=⟨v,r⟩)
    (slot : old b.slot=pick (base ⟨v,r⟩)) (on : (L).placement.live b=true) :
    ∃y : O b, y.record.1.key≤(label q v:ℝ)+(NativeRoles.phase T ⟨v,r⟩).offset := by
  let op := NativeRoles.attach E i u v edge source ⟨r,.scalar (NativeGraftSoftTargets.real mode)⟩
  have hardX := NativeMemoryShort.owner_soft q P u j ox
  have hardY := NativeMemoryShort.owner_soft q P v j oy
  have reg : op∈NativeRoles.operations E T (P).guard := NativeGraftInteriorOperations.registered T (P).guard i edge j hardX hardY
    (by simpa only [NativeRoles.table_read] using ox) (by simpa only [NativeRoles.table_read] using oy)
    _ src _ (by rcases mode with rfl|rfl|rfl <;> simp [NativeGraftInteriorOperations.targets])
  obtain ⟨idx,num⟩ := NativeBaseHardPaths.numbered reg
  obtain ⟨row,issued,kind,tail,dest,sent⟩ := NativeAssignedGraftLaneWrites.actual q limit chosen idx op ⟨num,tight⟩ supply.path
    supply.ticket supply.handle b supply.seen.record supply.seen.address.symm supply.token role supply.issued slot supply.live
    ((NativeMemoryJobs.roster_exact q P D _).mp supply.roster).2 on _ supply.used
  have tailSite : row.tail.site=u := congrArg Address.site (congrArg NativeRoles.Operation.tail kind)
  have headSite : row.head.site=v := congrArg Address.site (congrArg NativeRoles.Operation.head kind)
  have senderSite : supply.handle.site=u := congrArg Address.site supply.named
  have alias_ : base supply.handle.role=base row.tail.role := by
    rw [tail,supply.token,supply.named];cases source with | mk r k => cases r <;> rfl
  have slotEq : old supply.handle.slot=old row.tail.slot := by rw [tail,supply.launch,supply.issued]
  have ep : 0≤epsilon := by norm_num [epsilon]
  have travel := NativeAssignedMountedAliasMotion.actual q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon row issued supply.handle alias_ slotEq _ _
    (NativeAssignedMountedMotion.amount q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon ep _) (NativeAssignedMountedMotion.amount q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon ep _)
  rw [NativeMemoryShort.work q P D row delta j (tailSite ▸ ox) (headSite ▸ oy),senderSite,tailSite,headSite,
    show row.op.id=i from congrArg NativeRoles.Operation.id kind,dest] at travel
  let w := (((E).get i).weight:ℝ)
  let x := NativeBodyMemory.radius G u
  let y := NativeBodyMemory.radius G v
  let fee := max ((delta:ℝ)*(w+x+y)) (max (2*epsilon*x) (2*epsilon*y))
  have nx : 0≤x := NNReal.coe_nonneg _
  have nn : 0≤fee := (mul_nonneg (mul_nonneg (by norm_num) ep) nx).trans ((le_max_left ..).trans (le_max_right ..))
  have radiusU : (((T).get u).radius:ℝ)=x := by rw [NativeRoles.table_read];rfl
  have radiusV : (((T).get v).radius:ℝ)=y := by rw [NativeRoles.table_read];rfl
  have oldPrice : supply.seen.record.1.key+fee≤NativeSoftBudgets.sentinelLimit G (label q) v := by
    apply NativeSoftBudgets.low_to_sentinel edge tight (NativeBaseHigh.paper_caps q v j oy) key
    change fee≤max ((w+((T).get u).radius+((T).get v).radius)/786432) (max (2*((T).get u).radius/65536) (2*((T).get v).radius/65536))
    rw [radiusU,radiusV];unfold fee delta epsilon;push_cast;ring_nf;exact le_rfl
  have bill := oldPrice.trans (phase q v j oy r mode)
  have diff : supply.handle≠b := by
    intro same
    have uv := senderSite.symm.trans ((congrArg Copy.site same).trans (congrArg Address.site role))
    have pos : 0<((E).get i).weight := by simpa only [HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
    rw [uv] at tight;exact (lt_add_of_pos_right _ pos).ne tight.symm
  have scalar : ∃h,row.op.effect=.scalar h := by rw [kind];exact ⟨_,rfl⟩
  obtain ⟨hr,send⟩ := scalar
  have quoted : NativeCopiedProxyTimes.charge q P row (label q u)≤(label q v:ℝ)+(NativeRoles.phase T ⟨v,r⟩).offset := by
    have dist : (label q u:ℝ)+((E).get i).weight=(label q v:ℝ) := by exact_mod_cast tight
    rw [NativeCopiedProxyTimes.charge,kind];exact (congrArg (·+(NativeRoles.phase T ⟨v,r⟩).offset) dist).le
  obtain ⟨event,cost⟩ := NativePreparedQuotedWriters.actual q P D (cfg) routing compare supply.seen row issued _ sent send
    (dest ▸ diff) fee nn (dest ▸ travel) _ quoted bill
  exact dest ▸ ⟨event,cost⟩

end UndirectedSSSP.NativeAssignedGraftLowExit
