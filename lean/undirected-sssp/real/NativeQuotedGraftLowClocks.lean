import NativeQuotedRouting
import NativeGraftLowClocks
import NativeQuotedGraftWriters
import NativeQuotedGraftSource
/-! Correctness with independently prepared certified root itineraries.

 A low site's actual H callback is supplied by the hard station on its
genuine host arm. The same numbered source-compatible choices also realize
the exterior writes and every protected passive continuation. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeQuotedGraftLowClocks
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
open NativeQuotedObservations (Seen)
open NativeGraftLowClocks (Chosen actual live)
open NativeCopiedReceipts (compiled)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : NativeGraftWords.ServiceForest)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "D" => NativeGraftWords.forest q limit delta positive
variable (routing : NativeQuotedRouting.Family q (NativeRadialCompiler.parameters q.addresses.size)
  (NativeGraftWords.forest q limit delta positive) delta epsilon 0)
local notation "K" => capacity q D
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "L" => program q P D delta epsilon 0
local notation "host" => NativeSoftDemand.Host G

variable (compare : DecidableLE ℝ)
local notation "O" => NativeQuotedObservations.Seen q P D delta epsilon 0 routing compare
open NativeGraftLowClocks (Chosen actual live)

theorem source {pick : Address N→Fin K} (first : pick ⟨q.source,.hard⟩=0) :
    let a := actual q limit pick ⟨q.source,.hard⟩
    ∃x : O a,x.record.2.direct a=some 0 ∧ x.record.1.key=0 := by
  intro a
  have eq : a=(NativeMemoryRegistration.raw q P D delta epsilon 0).source := by unfold a actual;rw [show base ⟨q.source,.hard⟩=⟨q.source,.hard⟩ from rfl,first];rfl
  rw [eq];exact NativeQuotedGraftSource.source q limit routing compare

theorem low {pick : Address N→Fin K} (chosen : Chosen q limit pick) (v : Fin N) (j : Fin (G).bodyCount)
    (owned : (G).owner.get v=some j) (classified : (NativeSoftBudgets.classifier G (label q)).low v=true)
    (sender : O (actual q limit pick ⟨host v,.hard⟩))
    (raw : sender.record.2.direct (actual q limit pick ⟨host v,.hard⟩)=some (label q (host v)))
    (onTime : sender.record.1.key≤(label q (host v):ℝ)) :
    ∃y : O (actual q limit pick ⟨v,.late⟩),y.record.1.key≤NativeSoftBudgets.lowLimit G (label q) v := by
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
  have effects := sender.root.effects
  have stored := effects.issued sender.sample sender.archived batch installed price fixed (.hostWake target w.beta)
    (List.mem_singleton_self _) target ((price:ℝ)+16*w.beta) rfl
  have diff : src≠dst := by intro eq; cases congrArg (fun a : Handle q D => a.role.role) eq
  have nn : 0≤w.beta := NativeDelays.cached_beta_nonneg G v
  have due : (price:ℝ)+16*w.beta≤NativeSoftBudgets.lowLimit G (label q) v :=
    NativeSoftBudgets.wake_scalar (label q) classified (NativeBaseHigh.paper_caps q v j owned)
  exact NativeQuotedScalarFlow.actual q P D delta epsilon 0 routing compare sender dst diff (live q limit chosen _)
    (NativeBaseSoftClocks.late_real soft) sender.sample sender.archived le_rfl sender.root_id _ stored (delta*w.beta)
    (mul_nonneg delta.coe_nonneg nn) clock _ due
    ((add_le_add onTime (mul_le_mul_of_nonneg_right (show (delta:ℝ)≤16 by norm_num [delta]) nn)).trans due)

end UndirectedSSSP.NativeQuotedGraftLowClocks
