import NativeMemoryScalarDelivery
import NativeGraftExteriorRows

/-! A low site's actual H callback is supplied by the hard station on its
genuine host arm. The same numbered source-compatible choices also realize
the exterior writes and every protected passive continuation. -/
noncomputable section
set_option maxHeartbeats 2100000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftLowClocks
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeRoles (Address)
open NativeCopiedRows (Copy)
open NativeMemoryJobs (Handle capacity)
open NativeMemoryCopies (pack lift)
open NativeOldRegistration (base)
open NativeFiberSelectedPaths (active path)
open NativeCopiedBoundary (label)
open NativeMemoryProgram (program)
open NativeCopiedAdmission (Seen jobs)
open NativeCopiedReceipts (compiled)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : NativeGraftWords.ServiceForest)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "D" => NativeGraftWords.forest q limit delta positive
local notation "K" => capacity q D
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "L" => program q P D delta epsilon 0
local notation "host" => NativeSoftDemand.Host G

def Chosen (pick : Address N→Fin K) := (∀v,pick v≤(F).last v) ∧ NativeGraftExteriorRows.Issued q limit pick ∧
  NativeGraftPassivePaths.Offered q limit pick ∧ ∀w,active q P (.host w) → Nonempty (path q P F delta ⟨w.host,.hard⟩) →
    NativeGraftRegistration.hook q limit delta positive epsilon pick w

theorem common : ∃ pick : Address N→Fin K,pick ⟨q.source,.hard⟩=0 ∧ Chosen q limit pick := by
  obtain ⟨pick,src,below,offered⟩ := NativeGraftPassivePrices.with_slots q limit
  exact ⟨pick,src,below,fun id op sel walk => (offered (.original id op) sel walk).1,
    fun id op sel walk => (offered (.original id op) sel walk).2,fun w sel walk => offered (.host w) sel walk⟩

def actual (pick : Address N→Fin K) (a : Address N) : Handle q D := lift (⟨a,pick (base a)⟩ : Copy N K) 0

theorem live {pick : Address N→Fin K} (chosen : Chosen q limit pick) (a : Address N) :
    (L).placement.live (actual q limit pick a)=true := by
  have enabled := NativeGraftWords.live_slot q limit delta positive pick chosen.1 a
  let older := NativeMemoryRegistration.prior q P D delta 0
  exact (NativeMemoryCopies.native_live G older.placement (NativeMemoryJobs.scope q P D delta epsilon) _ enabled).1

theorem source (compare : DecidableLE ℝ) {pick : Address N→Fin K} (first : pick ⟨q.source,.hard⟩=0) :
    let a := actual q limit pick ⟨q.source,.hard⟩
    ∃x : Seen L a,x.record.2.direct a=some (label q q.source) ∧ x.record.1.key=(label q q.source:ℝ) := by
  intro a
  have isSource : a=(L).source := by
    change (⟨⟨q.source,.hard⟩,pack (pick ⟨q.source,.hard⟩) 0⟩ : Copy N (2*K))=_
    rw [first]; rfl
  rw [isSource,(NativeCopiedBoundary.potential q).source,NNReal.coe_zero]
  exact NativeGraftSource.source q limit compare

theorem low {pick : Address N→Fin K} (chosen : Chosen q limit pick) (v : Fin N) (j : Fin (G).bodyCount)
    (owned : (G).owner.get v=some j) (classified : (NativeSoftBudgets.classifier G (label q)).low v=true)
    (sender : Seen L (actual q limit pick ⟨host v,.hard⟩))
    (raw : sender.record.2.direct (actual q limit pick ⟨host v,.hard⟩)=some (label q (host v)))
    (onTime : sender.record.1.key≤(label q (host v):ℝ)) :
    ∃y : Seen L (actual q limit pick ⟨v,.late⟩),y.record.1.key≤NativeSoftBudgets.lowLimit G (label q) v := by
  let src := actual q limit pick ⟨host v,.hard⟩
  let dst := actual q limit pick ⟨v,.late⟩
  let w : NativeRoles.Wake N := ⟨host v,v,((T).get v).envelope.beta⟩
  let price := label q (host v)
  have soft := NativeMemoryShort.owner_soft q P v j owned
  have gen : w∈NativeRoles.wakes T := NativeRoles.wake_registered G v (by simpa only [NativeRoles.table_read] using soft)
  have selected : active q P (.host w) := ⟨gen,by
    have pos := NativeMemoryRegistration.soft q P v j owned
    exact ⟨by exact_mod_cast pos,(NativeSoftBudgets.classifier G (label q)).hosts v classified⟩⟩
  have reached := NativeFiberSelectedPaths.real q P F delta ⟨host v,.hard⟩ (NativeBaseHardPaths.hard_real (NativeBaseSoftClocks.host_marked q P v))
  obtain ⟨installed,clock⟩ := chosen.2.2.2 w selected reached
  let target := NativeCopiedProxyTimes.headFire L dst
  let batch : PhysicalBusiness.Batch (OriginalRows.graph (HardeningPipeline.edges q.numerical)) Copy.site :=
    ⟨src,.direct src.index.val,[.hostWake target w.beta]⟩
  have fixed := ExteriorWrites.direct_source batch sender.record.1 sender.record.2 price
    (congrArg PhysicalBusiness.Donor.direct sender.address.symm) raw
  have stored : NativeMemoryScalarDelivery.literal q P D delta epsilon 0 sender dst ((price:ℝ)+16*w.beta)∈sender.root.after.offers :=
    NativeActivePropagation.written_at_cut (compiled L) (L).seeds (jobs L) (GraphForest.initial (L).source) sender.root sender.opened
      sender.sample sender.archived batch installed price fixed (.hostWake target w.beta) (List.mem_singleton_self _) target _ rfl
  have diff : src≠dst := by intro eq; cases congrArg (fun a : Handle q D => a.role.role) eq
  have nn : 0≤w.beta := NativeDelays.cached_beta_nonneg G v
  have due : (price:ℝ)+16*w.beta≤NativeSoftBudgets.lowLimit G (label q) v :=
    NativeSoftBudgets.wake_scalar (label q) classified (NativeBaseHigh.paper_caps q v j owned)
  exact NativeMemoryScalarDelivery.deliver q P D delta epsilon 0 sender dst diff
    (NativeMemoryProgram.covers q P D delta epsilon 0 dst (live q limit chosen _) (NativeBaseSoftClocks.late_real soft))
    _ stored (delta*w.beta) (mul_nonneg delta.coe_nonneg nn) clock _ due
    ((add_le_add onTime (mul_le_mul_of_nonneg_right (show (delta:ℝ)≤16 by norm_num [delta]) nn)).trans due)

end UndirectedSSSP.NativeGraftLowClocks
