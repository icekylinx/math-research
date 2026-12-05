import NativeQuotedRouting
import NativeQuotedGraftActiveServices
import NativeQuotedGraftWriters
/-! Correctness with independently prepared certified root itineraries.

 Physical service of a backward-selected sentinel. The active bound
is evaluated with its actual memory, while the independently selected
passive ticket is ready in the serving callback's real pre-bank. -/
noncomputable section
set_option maxHeartbeats 1900000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeQuotedGraftDirectStep
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (Handle capacity roster)
open NativeMemoryCopies (old bottom)
open NativeMemoryProgram (program)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeGraftLowClocks (Chosen actual)
open NativeQuotedGraftEntryPayment (Received)
open NativeGraftPassivePaths (Witness)
open NativeQuotedObservations (Seen)
open NativeCopiedReceipts (compiled)
open NativeCopiedBoundary (label)
open NativeRoles (Address)
open NativeOldRegistration (test base)
open NativeBodyMemory (radius)
open NativeBodyPaths (Seed Leg)
open RawRetirement (Protected)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : NativeGraftWords.ServiceForest)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "D" => NativeGraftWords.forest q limit delta positive
variable (routing : NativeQuotedRouting.Family q (NativeRadialCompiler.parameters q.addresses.size)
  (NativeGraftWords.forest q limit delta positive) delta epsilon 0)
local notation "K" => capacity q D
local notation "L" => program q P D delta epsilon 0
local notation "clock" => NativeMemoryJobs.clock q P D delta epsilon (NativeMemoryRegistration.micro q)
local notation "scope" => NativeMemoryJobs.scope q P D delta epsilon

variable (compare : DecidableLE ℝ)
local notation "O" => Seen q P D delta epsilon 0 routing compare

open NativeQuotedGraftActiveServices (Served)
open NativeCopiedReadyRows (Scope proxy)
open NativeBodyMemory (native)
open NativeMemoryCopies (read)
open NativeMemoryOperating (currentRow)
open MemoryBands (Band advance)
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations E T (P).guard
local notation "kept" => NativeCopiedRows.register ops (L).placement (L).permits

theorem actual {pick : Address N→Fin K} (choose : Chosen q limit pick) {start : Fin N} (root : Received q limit routing compare pick start)
    (j : Fin (G).bodyCount) (r : currentRow q D) (stored : r∈kept)
    (from_ : r.tail.role.role=.receipt) (to_ : r.head.role.role=.sentinel) (slots : old r.launchSlot=old r.fromSlot)
    (dest : old r.head.slot=pick ⟨r.head.site,.sentinel⟩) (launcher : proxy r∈roster q P D)
    (c : Handle q D) (x : O c) (listed : c∈roster q P D) (oc : (G).owner.get c.site=some j)
    (here : Scope T (L).placement c r) (direct : currentRow q D) (registered : direct∈kept)
    (receiver : direct.head=r.head) (edgeId : direct.op.id=r.op.id)
    (callback : NativeCopiedReceipts.Callback (L).placement direct x.record (label q r.tail.site))
    (ox : (G).owner.get r.tail.site=some j) (oy : (G).owner.get r.head.site=some j)
    (tight : label q r.tail.site+((E).get r.op.id).weight=label q r.head.site)
    (high : (NativeSoftBudgets.classifier G (label q)).low r.head.site=false)
    (walk : Protected (Seed start) (Leg G j) ⟨r.head.site,.receipt⟩) (past next : Band ℝ)
    (nativeX : native M r.tail.site=some next) (endBand : read M r.head=some (some past)) (B : Fin N→ℝ)
    (by_ : B r.head.site=past.bottom)
    (bx : B r.tail.site=(advance past next (decide (4*max (radius G r.tail.site:ℝ) (radius G r.head.site)<((E).get r.op.id).weight))).bottom)
    (launchBand : read M (proxy r)=some (some (advance past next (decide (4*max (radius G r.tail.site:ℝ) (radius G r.head.site)<((E).get r.op.id).weight)))))
    (effect : ∃h,direct.op.effect=.scalar h) (time : x.record.1.key≤NativeActivePayments.limit G (label q) B r.tail.site) :
    Served q limit routing compare pick j r.head (NativeActivePayments.limit G (label q) B r.head.site) := by
  let cap := NativeActivePayments.limit G (label q) B r.head.site
  have rx := NativeMemoryShort.owner_soft q P r.tail.site j ox
  have ry := NativeMemoryShort.owner_soft q P r.head.site j oy
  have bodyX : NativeBodyPaths.BodySite G j r.tail.site := ⟨rx,by simpa only [NativeRoles.table_read] using ox⟩
  have bodyY : NativeBodyPaths.BodySite G j r.head.site := ⟨ry,by simpa only [NativeRoles.table_read] using oy⟩
  have formula (f : ℝ) (charge : NativeActivePayments.Charge G B r.tail.site r.head.site ((E).get r.op.id).weight f) :
      x.record.1.key+f≤cap :=
    (add_le_add_left time f).trans (NativeActivePayments.step_paid r.op.original tight bodyX bodyY B charge)
  have down : B r.tail.site=B r.head.site ∨ B r.tail.site≤radius G r.tail.site := by
    obtain ⟨b,found,_,bounded,_⟩ := NativeGraftNativeEntry.native_bottom q r.tail.site j ox
    have eq := Option.some.inj (found.symm.trans nativeX);subst b
    rcases MemoryBands.advance_shape past next (decide (4*max (radius G r.tail.site:ℝ) (radius G r.head.site)<((E).get r.op.id).weight)) with own|⟨same,_,_⟩
    · exact .inr (by rw [bx,own];exact bounded)
    · exact .inl (by rw [bx,same,by_])
  have free : x.record.1.key≤cap := by simpa only [add_zero] using formula 0 (.regular down (.inl le_rfl))
  obtain ⟨num,_,enabled,_,_⟩ := (NativeCopiedRows.register_exact ..).mp stored
  have ticket := (NativeRoles.operations_roles T (P).guard (List.fst_mem_of_mem_zipIdx num)).2.1
  have haveY := (NativeMemoryJobs.roster_exact q P D r.head).mpr ⟨ticket,enabled⟩
  have role : r.head.role=⟨r.head.site,.sentinel⟩ := congrArg (NativeRoles.Address.mk r.head.site) to_
  have own (y : O r.head) (bound : y.record.1.key≤cap) := NativeQuotedGraftActiveServices.own q limit routing compare choose root j r.head
    to_ dest haveY oy high walk y cap bound
  by_cases equal : c=r.head
  · subst c;exact own x free
  obtain ⟨real,scalar⟩ := effect
  have ideal : NativeCopiedProxyTimes.charge q P r (label q r.tail.site)≤cap := by
    apply le_trans _ (NativeActivePayments.sentinel_le G (label q) B r.head.site)
    have dist : (label q r.tail.site:ℝ)+((E).get r.op.id).weight=(label q r.head.site:ℝ) := by exact_mod_cast tight
    unfold NativeCopiedProxyTimes.charge NativeSoftBudgets.sentinelLimit
    rw [dist,show r.op.head=⟨r.head.site,.sentinel⟩ from role]
  have send (f : ℝ) (nn : 0≤f) (travel : test f (clock c) (clock r.head)=true) (bill : x.record.1.key+f≤cap) : Served q limit routing compare pick j r.head cap := by
    have cost : NativeCopiedProxyTimes.charge q P direct (label q r.tail.site)=NativeCopiedProxyTimes.charge q P r (label q r.tail.site) := by
      unfold NativeCopiedProxyTimes.charge
      rw [edgeId,show direct.op.head=r.op.head from congrArg NativeCopiedRows.Copy.role receiver]
    obtain ⟨y,arrived⟩ := NativeQuotedGraftWriters.actual q P D delta epsilon 0 routing compare x direct registered _ callback scalar
      (receiver ▸ equal) f nn (receiver ▸ travel) cap (cost ▸ ideal) bill
    revert y;rw [receiver];intro y arrived;exact own y arrived
  have branches := NativeGraftActiveLeg.classify q D (NativeGraftWords.all_shapes q limit delta positive) r stored c from_ to_ slots
    listed launcher here j oc ox oy past next nativeX endBand B by_ bx launchBand
  rcases branches with ⟨home,shared⟩ | ⟨fee,nn,paid,bill⟩
  · obtain ⟨t,valid,on,ready|⟨paid,cheap⟩⟩ := NativeQuotedGraftSharedCatchup.actual q limit routing compare choose start root j r.head.site oy
      walk c r.head x role dest oc home shared
    · exact ⟨c,x,t,listed,oc,here.first,home,shared,free,valid,on,ready⟩
    · let base := NativeSoftBudgets.sentinelLimit G (label q) r.head.site
      have exactBase : (label q r.head.site:ℝ)+radius G r.head.site-((T).get r.head.site).envelope.b.eval=base := by
        change _=(label q r.head.site:ℝ)+(((T).get r.head.site).radius-((T).get r.head.site).envelope.b.eval)
        have rad : (((T).get r.head.site).radius:ℝ)=radius G r.head.site := by rw [NativeRoles.table_read];rfl
        rw [rad];ring
      have due := cheap.trans_le (exactBase.le.trans (NativeActivePayments.sentinel_le G (label q) B r.head.site))
      exact send (2*(radius G r.head.site:ℝ)/65536) (div_nonneg (mul_nonneg (by norm_num) (NNReal.coe_nonneg _)) (by norm_num)) paid due.le
  · exact send fee nn paid (formula fee bill)

end UndirectedSSSP.NativeQuotedGraftDirectStep
