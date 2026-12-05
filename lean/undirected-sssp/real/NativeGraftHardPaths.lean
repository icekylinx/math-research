import NativeGraftEmitter
import NativeMemoryPaidOrder

/-! Hard-to-hard tight predecessors propagate on their actual numbered
graft copies across any sequence of roots. The raw and scalar effects share
their physical destination and the strict gap orders the write before the read. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftHardPaths
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeRoles (Address)
open NativeCopiedRows (Copy Registered)
open NativeMemoryJobs (Handle capacity)
open NativeMemoryCopies (old pack)
open NativeOldRegistration (base test)
open NativeFiberSelectedPaths (active path)
open NativeCopiedBoundary (label)
open NativeMemoryProgram (program)
open NativeCopiedAdmission (Seen)
open NativeCopiedReceipts (compiled Callback)
open NativeMemoryOperating (currentRow)
open NativeGraftLowClocks (Chosen actual)
open NativeBaseHardPaths (Marked Path)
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
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "L" => program q P D delta epsilon 0
local notation "ops" => NativeRoles.operations E T (P).guard
local notation "kept" => NativeCopiedRows.register ops (L).placement (L).permits
local notation "clock" => NativeMemoryJobs.clock q P D delta epsilon (NativeMemoryRegistration.micro q)
abbrev hard (pick : Address N→Fin K) (v : Fin N) := actual q limit pick ⟨v,.hard⟩

theorem emit {pick : Address N→Fin K} (chosen : Chosen q limit pick) {u v : Fin N}
    (hu : Marked q P u) (hv : Marked q P v) (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v)
    (tight : label q u+((E).get i).weight=label q v) (x : Seen L (hard q limit pick u))
    (read : x.record.2.direct (hard q limit pick u)=some (label q u))
    (target : NativeRoles.Target) (role : target.role=.hard)
    (gen : NativeRoles.attach E i u v edge ⟨.hard,.direct ⟨u,.hard⟩⟩ target ∈ops) :
    let op := NativeRoles.attach E i u v edge ⟨.hard,.direct ⟨u,.hard⟩⟩ target
    ∃r : currentRow q D,r∈kept ∧ r.op=op ∧ r.head=hard q limit pick v ∧
      Callback (L).placement r x.record (label q u) ∧
      test (delta*((E).get i).weight) (clock (hard q limit pick u)) (clock (hard q limit pick v))=true := by
  intro op
  obtain ⟨id,number⟩ := NativeBaseHardPaths.numbered gen
  have origin := NativeFiberSelectedPaths.real q P F delta ⟨u,.hard⟩ (NativeBaseHardPaths.hard_real hu)
  have absent : (G).owner.get u=none := by
    cases h : (G).owner.get u with
    | none => rfl
    | some j => exact Bool.noConfusion (hu.symm.trans (NativeMemoryShort.owner_soft q P u j h))
  have outside : NativeBodyMemory.sameBody (G).owner.get op.tail.site op.head.site=false := by
    change NativeBodyMemory.sameBody (G).owner.get u v=false
    simp [NativeBodyMemory.sameBody,absent]
  have live := NativeGraftLowClocks.live q limit chosen (⟨u,.hard⟩ : Address N)
  obtain ⟨r,stored,kind,tail,head,callback,_⟩ := NativeGraftEmitter.installed q limit chosen id op ⟨number,tight⟩ origin
    outside (hard q limit pick u) (hard q limit pick u) x rfl (NativeMemoryCopies.old_pack ..) (NativeMemoryCopies.old_pack ..)
    live live (label q u) (.inl ⟨rfl,rfl,read⟩)
  have dest : op.head=⟨v,.hard⟩ := congrArg (NativeRoles.Address.mk v) role
  rw [dest] at head
  refine ⟨r,stored,kind,head,callback,?_⟩
  have bound := NativeMemoryOperating.edge q P D delta epsilon delta.coe_nonneg (by norm_num [epsilon])
    (by norm_num [NativeRadialCompiler.parameters]) (NativeGraftWords.all_shapes q limit delta positive) 0 r stored
  rw [tail,head,kind] at bound
  have ux := NativeDelays.hard_radius_zero G u hu
  have vy := NativeDelays.hard_radius_zero G v hv
  have ru : NativeBodyMemory.radius G u=0 := by simpa only [NativeRoles.table_read,NativeBodyMemory.radius,NNReal.coe_eq_zero] using ux
  have rv : NativeBodyMemory.radius G v=0 := by simpa only [NativeRoles.table_read,NativeBodyMemory.radius,NNReal.coe_eq_zero] using vy
  have work : (NativeDelays.operation delta (P).guard T op).work=delta*((E).get i).weight := by
    change (NativeDelays.row delta (P).guard .hard target.role ((T).get u) ((T).get v) ((E).get i).weight).work=_
    simp [NativeDelays.row,NativeDelays.interior,hu,ux,vy]
  change test (max (NativeDelays.operation delta (P).guard T op).work
    (max (2*epsilon*NativeBodyMemory.radius G u) (2*epsilon*NativeBodyMemory.radius G v))) _ _=true at bound
  simp only [work,ru,rv,mul_zero,max_self,max_eq_left (mul_nonneg delta.coe_nonneg (NNReal.coe_nonneg _))] at bound
  exact bound

theorem step (compare : DecidableLE ℝ) {pick : Address N→Fin K} (chosen : Chosen q limit pick)
    {u v : Fin N} (hu : Marked q P u) (hv : Marked q P v) (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v)
    (tight : label q u+((E).get i).weight=label q v) (x : Seen L (hard q limit pick u))
    (read : x.record.2.direct (hard q limit pick u)=some (label q u)) (onTime : x.record.1.key≤(label q u:ℝ)) :
    ∃y : Seen L (hard q limit pick v),y.record.2.direct (hard q limit pick v)=some (label q v) ∧ y.record.1.key=(label q v:ℝ) := by
  let source : NativeRoles.Source N := ⟨.hard,.direct ⟨u,.hard⟩⟩
  have gen := NativeRoles.exterior_hard_target T (P).guard i edge hv
    (NativeRoles.exterior_hard_source T (P).guard (y:=v) (w:=((E).get i).weight) hu)
  obtain ⟨r,raw,rk,rh,rr,rc⟩ := emit q limit chosen hu hv i edge tight x read ⟨.hard,.write .direct⟩ rfl gen.1
  obtain ⟨s,scalar,sk,sh,sr,sc⟩ := emit q limit chosen hu hv i edge tight x read ⟨.hard,.scalar rfl⟩ rfl gen.2
  have positive : 0<(((E).get i).weight:ℝ) := by
    exact_mod_cast (show 0<((E).get i).weight by simpa only [HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i)
  have stepEq : (label q u:ℝ)+((E).get i).weight=(label q v:ℝ) := by exact_mod_cast tight
  have nn := mul_nonneg delta.coe_nonneg positive.le
  have gap : x.record.1.key+delta*((E).get i).weight<(label q v:ℝ) := by rw [←stepEq]; unfold delta; push_cast; linarith
  have diff : hard q limit pick u≠hard q limit pick v := by
    intro eq
    have eqv : u=v := congrArg Copy.site eq
    rw [eqv] at stepEq
    linarith
  have scalarEffect : ∃h,s.op.effect=.scalar h := by rw [sk]; exact ⟨rfl,rfl⟩
  obtain ⟨real,effect⟩ := scalarEffect
  have value : NativeCopiedProxyTimes.charge q P s (label q u)≤(label q v:ℝ) := by
    rw [NativeCopiedProxyTimes.charge,sk]
    change (label q u:ℝ)+((E).get i).weight+0≤_
    simpa only [add_zero] using stepEq.le
  obtain ⟨y,upper⟩ := NativeMemoryScalarDelivery.actual q P D delta epsilon 0 x s scalar _ sr effect (sh ▸ diff)
    _ nn (sh ▸ sc) _ value gap.le
  revert y
  rw [sh]
  intro y upper
  have lower := NativeGraftSource.lower q P D delta epsilon 0 (hard q limit pick v) y
  change (NativeRoles.baselines G (label q) (NativeCopiedBoundary.metric q)).baseline
    (⟨v,.hard⟩ : Address N).index.val≤_ at lower
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index] at lower
  have price : y.record.1.key=(label q v:ℝ) := le_antisymm upper lower
  refine ⟨y,?_,price⟩
  have paid := NativeMemoryPaidOrder.actual q P D delta epsilon 0 x y _ nn rc (gap.trans_eq price.symm)
  have physical := NativeCopiedAdmission.read compare L (NativeMemoryProgram.ordered q P D delta epsilon 0)
    (NativeCopiedBoundary.potential q) x y r rr raw (lane:=.direct) (by rw [rk]; rfl)
    (by rw [show r.op.id=i from congrArg NativeRoles.Operation.id rk,rh]; exact tight) paid
  rwa [rh] at physical

theorem path_exact (compare : DecidableLE ℝ) {pick : Address N→Fin K} (chosen : Chosen q limit pick)
    (source : pick ⟨q.source,.hard⟩=0) {v : Fin N} (walk : Path q P v) :
    ∃y : Seen L (hard q limit pick v),y.record.2.direct (hard q limit pick v)=some (label q v) ∧ y.record.1.key=(label q v:ℝ) := by
  induction walk with
  | source => exact NativeGraftLowClocks.source q limit compare source
  | step before marked i edge tight ih =>
    obtain ⟨x,raw,onTime⟩ := ih
    exact step q limit compare chosen before.mark marked i edge tight x raw onTime.le

end UndirectedSSSP.NativeGraftHardPaths
