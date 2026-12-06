import NativeAssignedGraftEmitter
import NativeAssignedMountedEntryOperational
import NativeGraftEntryPayment

/-! A genuine exterior writer pays the first passive receipt of the
actual configured run. The copied row, archived write, promoted movement,
coordinate separation, and entry price all refer to the same physical handles. -/
noncomputable section
set_option maxHeartbeats 3800000
set_option Elab.async false
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAssignedGraftEntryPayment
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (Handle capacity roster)
open NativeCopiedRows (Copy)
open NativeCopiedBoundary (label)
open NativePreparedQuotedObservations (Seen)
open NativeCopiedReceipts (compiled)

open NativeGraftPassivePrices (delta epsilon positive)
open NativeAssignedGraftChoice (Chosen actual)
open NativeGraftExteriorFees (Mode Donor Moved Z)
open NativeGraftPassivePaths (Witness)
open NativeOldRegistration (base test)
open NativeRoles (Address Role)
open NativeFiberSelectedPaths (active path)
open NativeMemoryCopies (old bottom)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "D" => NativeAssignedGraftChoice.forest q limit
local notation "cfg" => NativeAssignedGraftChoice.configuration q limit
local notation "inside" => NativeAssignedMountedRows.mounted_root (NativeMemoryGraft.prices q delta) (NativeGraftedClocks.run q limit delta) positive
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok N
variable (routing : NativeAssignedGraftChoice.Routing q limit)
variable (compare : DecidableLE ℝ)
local notation "K" => capacity q D
local notation "L" => NativeAssignedGraftChoice.layout q limit
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "clock" => (cfg).family.clock
local notation "ptr" => NativeAssignedMountedMotion.pointer q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon

local notation "O" => Seen q P D (cfg) routing compare

def Received (pick : Address N→Fin K) (v : Fin N) :=
  let t := actual q limit pick ⟨v,.entry⟩
  Witness q (.mounted limit) pick ⟨v,.entry⟩ t ∧ t∈(compiled L).tickets ∧
    ∃(a : Handle q D) (x : O a),DirectReceipts.Written (compiled L) x.record t .receipt (label q v) ∧ NativePreparedQuotedFirstReceipt.Paid q P D (cfg) routing compare x t

theorem height (mode : Mode) (r : Address N) (a : Handle q D) (active : a.role=base r) (tail : Donor mode r.role) :
    ((ptr) a).position.container.height≤Moved mode ((T).get r.site).radius := by
  have between : a.site=r.site := (congrArg Address.site active : a.role.site=(base r).site)
  have radius : (((T).get r.site).radius:ℝ)=NativeBodyMemory.radius G a.site := by
    rw [between,NativeRoles.table_read];rfl
  cases mode with
  | low => rw [radius];exact NativeAssignedMountedMotion.amount q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon (by norm_num [epsilon]) a
  | hard =>
    have fixed := NativeAssignedMountedMotion.stationary q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon a (by rw [active];simp [base,show r.role=.hard from tail,NativeMemoryTargets.direction])
    rw [fixed,NativeEndpointMotion.fixed_height];exact le_rfl
  | high =>
    have fixed := NativeAssignedMountedMotion.stationary q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon a (by
      rw [active];rcases tail with h|h <;> simp [base,h,NativeMemoryTargets.direction])
    rw [fixed,NativeEndpointMotion.fixed_height];exact le_rfl

theorem pay {pick : Address N→Fin K} (chosen : Chosen q limit pick) (mode : Mode) (id : Nat) (op : NativeRoles.Operation E)
    (selected : active q P (.original id op)) (reach : Nonempty (path q P F delta (base op.tail)))
    (outside : NativeBodyMemory.sameBody (G).owner.get op.tail.site op.head.site=false)
    (fromMode : Donor mode op.tail.role) (head : op.head.role=.entry) (effect : op.effect=.write .receipt)
    (j : Fin (G).bodyCount) (target : (G).owner.get op.head.site=some j)
    (t a : Handle q D) (x : O a) (donor : t.role=op.tail) (launch : a.role=base op.tail)
    (oldDonor : old t.slot=pick (base op.tail)) (oldLaunch : old a.slot=pick (base op.tail))
    (liveT : (L).placement.live t=true) (here : a∈roster q P D)
    (raw : NativeAssignedGraftEmitter.Reads q limit op a x.record t (label q op.tail.site))
    (bound : NativeGraftExteriorGrants.Allowed q mode op (label q op.tail.site) x.record.1.key)
    (marked : mode=.hard→((T).get op.tail.site).hard=true) : Received q limit routing compare pick op.head.site := by
  let entry : Handle q D := actual q limit pick ⟨op.head.site,.entry⟩
  have role : op.head=⟨op.head.site,.entry⟩ := by cases v : op.head with | mk y b => rw [v] at head;cases head;rfl
  have liveA := ((NativeMemoryJobs.roster_exact q P D a).mp here).2
  obtain ⟨r,stored,kind,tail,dest,callback,after⟩ := NativeAssignedGraftEmitter.installed q limit chosen id op selected reach outside
    t a x.record x.address.symm donor oldDonor oldLaunch liveT liveA _ raw
  have endAt : r.head=entry := dest.trans (congrArg (actual q limit pick) role)
  have headTicket := (NativeRoles.operations_roles T (P).guard (List.fst_mem_of_mem_zipIdx selected.1)).2.1
  rw [role] at headTicket
  have ticket : entry∈roster q P D := (NativeMemoryJobs.roster_exact q P D _).mpr
    ⟨headTicket,NativeAssignedGraftChoice.live q limit chosen _⟩
  have oldTail : old a.slot=old r.tail.slot := by rw [tail,oldLaunch,oldDonor]
  have alias_ : base a.role=base r.tail.role := by
    rw [tail,donor,launch];cases op.tail with | mk v b => cases b <;> rfl
  let amt := Moved mode ((T).get op.tail.site).radius
  let fee := max (NativeDelays.operation delta (P).guard T op).work amt
  have positiveFee : 0≤fee := (NativeDelays.row_work_nonneg delta.coe_nonneg (P).guard op.tail.role op.head.role
    ((T).get op.tail.site) ((T).get op.head.site) ((E).get op.id).weight (NativeDelays.cached_beta_nonneg G _)).trans (le_max_left _ _)
  have tight : label q op.tail.site + ((E).get op.id).weight=label q op.head.site := selected.2
  have exactPrice : (label q op.tail.site:ℝ)+((E).get op.id).weight=label q op.head.site := by exact_mod_cast tight
  have funds := NativeGraftExteriorGrants.covers q mode op fromMode (.inl head) outside _ _ bound marked
  rw [exactPrice] at funds
  have envelope := NativeBaseEntryFunding.envelope q op.head.site j target
  have room : x.record.1.key+fee≤NativeCopiedRows.adjust T (bottom M) entry (label q entry.site) := by
    have entryPrice := NativeGraftNativeEntry.entry_price q (.mounted limit)
      (NativeAssignedGraftChoice.legacy q limit chosen) op.head.site j target (label q op.head.site)
    dsimp only [NativeGraftWords.forest,NativeMountedCopyMemory.run] at entryPrice
    change NativeCopiedRows.adjust T (bottom M) entry (label q entry.site)=
      (label q op.head.site:ℝ)-NativeBodyMemory.radius G op.head.site+((T).get op.head.site).envelope.a.eval/4 at entryPrice
    rw [entryPrice]
    have rad : (((T).get op.head.site).radius:ℝ)=NativeBodyMemory.radius G op.head.site := by rw [NativeRoles.table_read];rfl
    have grant : (((T).get op.head.site).budget:ℝ)=NativeBaseEntryFunding.grant q P op.head.site := by rw [NativeRoles.table_read]
    rw [rad,grant] at funds
    change x.record.1.key+fee≤ (label q op.head.site:ℝ)-_+_
    have nonneg := ((G).budget.get op.head.site).coe_nonneg
    change 0≤NativeBaseEntryFunding.grant q P op.head.site at nonneg
    split at funds <;> linarith
  have diff : a≠entry := by
    intro eq
    have sites : op.tail.site=op.head.site := (congrArg Address.site launch).symm.trans (congrArg Copy.site eq)
    have apart := NativeGraftExteriorGrants.disjoint q outside j (sites ▸ target)
    exact apart target
  have paid := NativeAssignedMountedEntryOperational.paid q P D 0 (inside) (guard) routing compare
    op r stored kind a entry x endAt alias_ oldTail rfl here ticket diff amt
    (height q limit mode op.tail a launch fromMode) positiveFee room
  have write := callback.written stored (order:=.receipt) (by cases kind;exact effect)
  change DirectReceipts.Written (compiled L) x.record r.head .receipt (label q op.tail.site+((E).get r.op.id).weight) at write
  rw [kind,tight,endAt] at write
  have listed := NativePreparedQuotedSelection.listed q P D (cfg) r stored
  rw [endAt] at listed
  refine ⟨⟨rfl,NativeMemoryCopies.old_pack ..,⟨_,NativeAssignedGraftChoice.native_read q limit chosen _⟩,role ▸ after⟩,
    listed,a,x,write,paid⟩

end UndirectedSSSP.NativeAssignedGraftEntryPayment
