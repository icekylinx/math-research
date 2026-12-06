import NativeGraftExteriorStrict
import NativeGraftEntryPayment
import NativeGraftHardPaths
import NativeMemoryAliasMotion

/-! A hard receiver reached from any legal exterior writer gets the exact
direct physical distance and fires at that distance. This permits
arbitrary soft-to-hard and repeated-body returns, with independent old
donor and launch lanes on the actual calibrated physical forest. -/
noncomputable section
set_option maxHeartbeats 3300000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftHardArrival
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (Handle capacity roster)
open NativeCopiedRows (Copy)
open NativeCopiedBoundary (label)
open NativeMemoryProgram (program)
open NativeCopiedAdmission (Seen)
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
local notation "K" => capacity q D
local notation "L" => program q P D delta epsilon 0
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "clock" => NativeMemoryJobs.clock q P D delta epsilon (NativeMemoryRegistration.micro q)
local notation "kept" => NativeCopiedRows.register (NativeRoles.operations E T (P).guard) (L).placement (L).permits

structure PhysicalSender {n c k : Nat} (src : NativeRoles.Source n) (u : Fin n) (pick : Address n→Fin k)
    (mem : Fin c→Fin k) (sample : Copy n c→Type) (record : (a:Copy n c)→sample a→PhysicalBusiness.Body (Copy n c))
    (available : Copy n c→Bool) (listed : Copy n c→Prop) (reached : Address n→Prop) (mark : Bool) (z : ℝ≥0) where
  mode : Mode
  originRole : Donor mode src.role
  ticket : Copy n c
  handle : Copy n c
  seen : sample handle
  token : ticket.role=⟨u,src.role⟩
  named : handle.role=base ⟨u,src.role⟩
  issued : mem ticket.slot=pick (base ⟨u,src.role⟩)
  launch : mem handle.slot=pick (base ⟨u,src.role⟩)
  live : available ticket=true
  roster : listed handle
  path : reached (base ⟨u,src.role⟩)
  used : (src.launch=.direct handle.role ∧ ticket=handle ∧ (record handle seen).direct ticket=some z) ∨
    (src.launch=.terminal handle.role ∧ (record handle seen).bank.done ticket=some z)
  soft : mode≠.hard→mark=false
  hard : mode=.hard→mark=true

abbrev Sender (pick : Address N→Fin K) (u : Fin N) (source : NativeRoles.Source N) :=
  PhysicalSender source u pick old (Seen L) (fun _ event => event.record.2) (L).placement.live
    (fun a => a∈roster q P D) (fun a => Nonempty (path q P F delta a)) ((T).get u).hard (label q u)

theorem nonnegative (m : Mode) (a : ℝ≥0) : 0≤Moved m a := by
  cases m <;> simp [Moved,epsilon,a.coe_nonneg]

theorem arrive (compare : DecidableLE ℝ) {pick : Address N→Fin K} (chosen : Chosen q limit pick)
    {u v : Fin N} (i : Fin q.packed.size) (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v)
    (tight : label q u+((E).get i).weight=label q v) (hv : ((T).get v).hard=true)
    {source : NativeRoles.Source N} (supply : Sender q limit pick u source)
    (eligible : source∈NativeRoles.externalSources T (P).guard u v ((E).get i).weight)
    (bound : NativeGraftExteriorGrants.Allowed q supply.mode (NativeRoles.attach E i u v edge source ⟨.hard,.write .direct⟩)
      (label q u) supply.seen.record.1.key) :
    let b := actual q limit pick ⟨v,.hard⟩
    ∃y : Seen L b,y.record.2.direct b=some (label q v) ∧ y.record.1.key=(label q v:ℝ) := by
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
    obtain ⟨r,stored,kind,tail,head,callback,_⟩ := NativeGraftEmitter.installed q limit chosen id cmd ⟨number,tight⟩ supply.path exterior
      supply.ticket a x supply.token supply.issued supply.launch supply.live ((NativeMemoryJobs.roster_exact q P D _).mp supply.roster).2 _ supply.used
    have dest : r.head=b := head.trans (congrArg (actual q limit pick) (congrArg (NativeRoles.Address.mk v) role))
    have oldTail : old a.slot=old r.tail.slot := by rw [tail,supply.launch,supply.issued]
    have alias_ : base a.role=base r.tail.role := by
      rw [tail,supply.token,supply.named];cases source with | mk r k => cases r <;> rfl
    have fixed := NativeMemoryOperating.stationary q P D delta epsilon r.head (by rw [dest];rfl)
    have fixedHeight : (pointer q P D delta epsilon r.head).position.container.height≤0 := by rw [fixed,NativeEndpointMotion.fixed_height]
    let al := Moved supply.mode ((T).get u).radius
    have an : 0≤al := nonnegative supply.mode ((T).get u).radius
    have senderHeight : (pointer q P D delta epsilon a).position.container.height≤al :=
      NativeGraftEntryPayment.height q limit supply.mode ⟨u,source.role⟩ a supply.named supply.originRole
    have travel := NativeMemoryAliasMotion.actual q P D delta epsilon delta.coe_nonneg (by norm_num [NativeRadialCompiler.parameters])
      (NativeGraftWords.all_shapes q limit delta positive) 0 r stored a alias_ oldTail al 0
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
  obtain ⟨y,upper⟩ := NativeMemoryScalarDelivery.actual q P D delta epsilon 0 x c stored _ offered scalar (ch ▸ diff)
    _ nn (ch ▸ travel) _ value gap.le
  revert y;rw [ch];intro y upper
  have lower := NativeGraftSource.lower q P D delta epsilon 0 b y
  change (NativeRoles.baselines G (label q) (NativeCopiedBoundary.metric q)).baseline (⟨v,.hard⟩ : Address N).index.val≤_ at lower
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index] at lower
  have price : y.record.1.key=(label q v:ℝ) := le_antisymm upper lower
  have paid := NativeMemoryPaidOrder.actual q P D delta epsilon 0 x y _ nn travel (gap.trans_eq price.symm)
  have physical := NativeCopiedAdmission.read compare L (NativeMemoryProgram.ordered q P D delta epsilon 0)
    (NativeCopiedBoundary.potential q) x y r saved written (lane:=.direct) (by rw [rawRole];rfl)
    (by rw [show r.op.id=i from congrArg NativeRoles.Operation.id rawRole,rh];exact tight) paid
  change y.record.2.direct r.head=some (label q r.head.site) at physical
  rw [rh] at physical
  exact ⟨y,physical,price⟩

end UndirectedSSSP.NativeGraftHardArrival
