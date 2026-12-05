import NativeAssignedGraftChoice
import NativeAssignedMountedLowClocks
/-! Correctness with independently prepared certified root itineraries.

 A low site's actual H callback is supplied by the hard station on its
genuine host arm. The same numbered source-compatible choices also realize
the exterior writes and every protected passive continuation. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedGraftLowClocks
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
open NativePreparedQuotedObservations (Seen)
open NativeAssignedGraftChoice (Chosen actual live)
open NativeCopiedReceipts (compiled)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "D" => NativeAssignedGraftChoice.forest q limit
local notation "cfg" => NativeAssignedGraftChoice.configuration q limit
variable (routing : NativeAssignedGraftChoice.Routing q limit)
local notation "K" => capacity q D
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "L" => NativeAssignedGraftChoice.layout q limit
local notation "host" => NativeSoftDemand.Host G

variable (compare : DecidableLE ℝ)
local notation "O" => NativePreparedQuotedObservations.Seen q P D (cfg) routing compare
open NativeAssignedGraftChoice (Chosen actual live)

theorem source {pick : Address N→Fin K} (first : pick ⟨q.source,.hard⟩=0) :
    let a := actual q limit pick ⟨q.source,.hard⟩
    ∃x : O a,x.record.2.direct a=some 0 ∧ x.record.1.key=0 :=
  NativeAssignedMountedObservations.chosen_source (NativeMemoryGraft.prices q delta)
    (NativeGraftedClocks.run q limit delta) positive epsilon routing compare first

theorem low {pick : Address N→Fin K} (chosen : Chosen q limit pick) (v : Fin N) (j : Fin (G).bodyCount)
    (owned : (G).owner.get v=some j) (classified : (NativeSoftBudgets.classifier G (label q)).low v=true)
    (sender : O (actual q limit pick ⟨host v,.hard⟩))
    (raw : sender.record.2.direct (actual q limit pick ⟨host v,.hard⟩)=some (label q (host v)))
    (onTime : sender.record.1.key≤(label q (host v):ℝ)) :
    ∃y : O (actual q limit pick ⟨v,.late⟩),y.record.1.key≤NativeSoftBudgets.lowLimit G (label q) v :=
  NativeAssignedMountedLowClocks.low (NativeMemoryGraft.prices q delta) (NativeGraftedClocks.run q limit delta)
    positive epsilon routing compare (by norm_num [delta]) chosen v j owned classified sender raw onTime

end UndirectedSSSP.NativeAssignedGraftLowClocks
