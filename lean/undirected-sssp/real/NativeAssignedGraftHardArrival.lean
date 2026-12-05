import NativePreparedQuotedPrices
import NativeGraftHardArrival
import NativeAssignedGraftEntryPayment
import NativePreparedQuotedWriters
import NativePreparedQuotedStrictReads
import NativeCappedForestPrices
/-! Correctness with independently prepared certified root itineraries.

 A hard receiver reached from any legal exterior writer gets the exact
direct physical distance and fires at that distance. This permits
arbitrary soft-to-hard and repeated-body returns, with independent old
donor and launch lanes on the actual calibrated physical forest. -/
noncomputable section
set_option maxHeartbeats 3300000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedGraftHardArrival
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

abbrev Observation (compare : DecidableLE ℝ) := Seen q P D (cfg) routing compare
abbrev Sender (compare : DecidableLE ℝ) (pick : Address N→Fin K) (u : Fin N) (source : NativeRoles.Source N) :=
  PhysicalSender source u pick old (Observation q limit routing compare) (fun _ event => event.record.2) (L).placement.live
    (fun a => a∈roster q P D) (fun a => Nonempty (path q P F delta a)) ((T).get u).hard (label q u)

theorem arrive (compare : DecidableLE ℝ) {pick : Address N→Fin K} (chosen : Chosen q limit pick)
    {u v : Fin N} (i : Fin q.packed.size) (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v)
    (tight : label q u+((E).get i).weight=label q v) (hv : ((T).get v).hard=true)
    {source : NativeRoles.Source N} (supply : Sender q limit routing compare pick u source)
    (eligible : source∈NativeRoles.externalSources T (P).guard u v ((E).get i).weight)
    (bound : NativeGraftExteriorGrants.Allowed q supply.mode (NativeRoles.attach E i u v edge source ⟨.hard,.write .direct⟩)
      (label q u) supply.seen.record.1.key) :
    let b := actual q limit pick ⟨v,.hard⟩
    ∃y : Observation q limit routing compare b,y.record.2.direct b=some (label q v) ∧ y.record.1.key=(label q v:ℝ) := by
  intro b
  let a := supply.handle
  let x := supply.seen
  have pos : 0<(((E).get i).weight:ℝ) := by exact_mod_cast (show 0<((E).get i).weight by simpa only [HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i)
  have distance : (label q u:ℝ)+((E).get i).weight=(label q v:ℝ) := by exact_mod_cast tight
  have apart : u≠v := by intro same; rw [same] at distance;linarith
  have diff : a≠b := by intro same;exact apart ((congrArg Address.site supply.named).symm.trans (congrArg Copy.site same))
  have exterior : NativeBodyMemory.sameBody (G).owner.get u v=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨j,_,owner⟩ := (NativeBodyMemory.sameBody_eq ..).mp yes
    exact Bool.noConfusion ((NativeMemoryShort.owner_soft q P v j owner).symm.trans hv)
  have rows := NativeRoles.exterior_hard_target T (P).guard i edge hv eligible
  let op := NativeRoles.attach E i u v edge source ⟨.hard,.write .direct⟩
  let fee := max (NativeDelays.operation delta (P).guard T op).work (Moved supply.mode ((T).get u).radius)
  have nn : 0≤fee := (NativeDelays.row_work_nonneg delta.coe_nonneg (P).guard source.role .hard ((T).get u)
    ((T).get v) ((E).get i).weight (NativeDelays.cached_beta_nonneg G _)).trans (le_max_left _ _)
  have gap : x.record.1.key+fee<(label q v:ℝ) := distance ▸ NativeGraftExteriorStrict.actual q supply.mode op supply.originRole rfl hv apart
    (label q u) x.record.1.key bound supply.soft supply.hard
  have emit (target : NativeRoles.Target) (role : target.role=.hard)
      (gen : NativeRoles.attach E i u v edge source target∈NativeRoles.operations E T (P).guard) :
      let cmd := NativeRoles.attach E i u v edge source target
      ∃r : currentRow q D,r∈kept ∧ r.op=cmd ∧ r.head=b ∧ Callback (L).placement r x.record (label q u) ∧ test fee (clock a) (clock b)=true := by
    intro cmd
    obtain ⟨id,number⟩ := NativeBaseHardPaths.numbered gen
    obtain ⟨r,stored,kind,tail,head,callback,_⟩ := NativeAssignedGraftEmitter.installed q limit chosen id cmd ⟨number,tight⟩ supply.path exterior
      supply.ticket a x.record x.address.symm supply.token supply.issued supply.launch supply.live ((NativeMemoryJobs.roster_exact q P D _).mp supply.roster).2 _ supply.used
    have dest : r.head=b := head.trans (congrArg (actual q limit pick) (congrArg (NativeRoles.Address.mk v) role))
    have oldTail : old a.slot=old r.tail.slot := by rw [tail,supply.launch,supply.issued]
    have alias_ : base a.role=base r.tail.role := by
      rw [tail,supply.token,supply.named];cases source with | mk r k => cases r <;> rfl
    have fixed := NativeAssignedMountedMotion.stationary q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon r.head (by rw [dest];rfl)
    have fixedHeight : ((ptr) r.head).position.container.height≤0 := by rw [fixed,NativeEndpointMotion.fixed_height]
    let al := Moved supply.mode ((T).get u).radius
    have an : 0≤al := nonnegative supply.mode ((T).get u).radius
    have senderHeight : ((ptr) a).position.container.height≤al :=
      NativeAssignedGraftEntryPayment.height q limit supply.mode ⟨u,source.role⟩ a supply.named supply.originRole
    have travel := NativeAssignedMountedAliasMotion.actual q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon r stored a alias_ oldTail al 0
      senderHeight fixedHeight
    rw [dest,kind,max_eq_left an] at travel
    refine ⟨r,stored,kind,dest,callback,?_⟩
    change test (max (NativeDelays.row delta (P).guard source.role target.role ((T).get u) ((T).get v) ((E).get i).weight).work al) _ _=true at travel
    rw [role] at travel;exact travel
  obtain ⟨r,written,rawRole,rh,saved,travel⟩ := emit ⟨.hard,.write .direct⟩ rfl rows.1
  obtain ⟨c,stored,scalarRole,ch,offered,_⟩ := emit ⟨.hard,.scalar rfl⟩ rfl rows.2
  have effect : ∃h,c.op.effect=.scalar h := by rw [scalarRole];exact ⟨rfl,rfl⟩
  obtain ⟨real,scalar⟩ := effect
  have value : NativeCopiedProxyTimes.charge q P c (label q u)≤(label q v:ℝ) := by
    rw [NativeCopiedProxyTimes.charge,scalarRole];change (label q u:ℝ)+((E).get i).weight+0≤_;simpa using distance.le
  obtain ⟨y,upper⟩ := NativePreparedQuotedWriters.actual q P D (cfg) routing compare x c stored _ offered scalar (ch ▸ diff)
    _ nn (ch ▸ travel) _ value gap.le
  revert y;rw [ch];intro y upper
  have lower := NativePreparedQuotedPrices.Seen.lower (label q) (NativeCopiedBoundary.metric q) y
  change (NativeCopiedRows.baselines G (label q) (NativeCopiedBoundary.metric q) (2*K)).baseline y.record.1.address≤y.record.1.key at lower
  rw [y.address,NativeCopiedRows.baseline_eq] at lower
  change (NativeRoles.baselines G (label q) (NativeCopiedBoundary.metric q)).baseline (⟨v,.hard⟩ : Address N).index.val≤_ at lower
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index] at lower
  have price : y.record.1.key=(label q v:ℝ) := le_antisymm upper lower
  have wr := saved.written (cache:=T) (factor:=(P).guard) written (order:=.direct) (by rw [rawRole];rfl)
  have dist : label q u+((E).get r.op.id).weight=label q r.head.site := by
    rw [show r.op.id=i from congrArg NativeRoles.Operation.id rawRole,rh];exact tight
  have physical := NativePreparedQuotedStrictReads.read q P D (cfg) routing compare x y diff _ nn travel
    (gap.trans_eq price.symm) r.head .direct (dist ▸ wr)
  change y.record.2.direct r.head=some (label q r.head.site) at physical
  rw [rh] at physical
  exact ⟨y,physical,price⟩

end UndirectedSSSP.NativeAssignedGraftHardArrival
