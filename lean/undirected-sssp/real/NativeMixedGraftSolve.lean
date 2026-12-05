import NativeQuotedGraftSolve
import NativeMixedForestBudget
import NativePhysicalOuterOffers

/-! An original-input solver whose actual normalized programs use the
prepared mixed path tapes. Its exterior alternatives are generated from
the input's own buffered discovery tables and adjacent physical names. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeMixedGraftSolve
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftPassivePrices (delta epsilon positive)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "D" => NativeGraftWords.forest q limit delta positive

def output :=
  let f := NativeGraftedClocks.run q limit delta
  NativeMemoryGraft.compile f (NativeGraftedNames.build f) (NativeMemoryGraft.prices q delta)

def offers : List (NativeRetimeMixedService.Offer
    (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q P D)) :=
  NativePhysicalOuterOffers.inventory (output q limit) positive delta epsilon

def routing : NativeQuotedRouting.Family q P D delta epsilon 0 :=
  NativeMixedForestBudget.routing q P D delta epsilon 0 (offers q limit)

def finish (compare : DecidableLE ℝ) : OutputChecker.Arrays n m ℝ≥0 :=
  NativeQuotedGraftSolve.finish q limit (routing q limit) compare

theorem checked (compare : DecidableLE ℝ) :
    OutputChecker.check (finish q limit compare) s=true :=
  NativeQuotedGraftSolve.checked q limit (routing q limit) compare

def failures (compare : DecidableLE ℝ) : Nat :=
  NativeMixedForestBudget.failed q P D delta epsilon 0 (offers q limit) compare

theorem failed_bound (compare : DecidableLE ℝ) :
    (failures q limit compare:ℝ)≤70*((104576*q.addresses.size:Nat):ℝ)+
      48*((NativeMemoryRegistration.raw q P D delta epsilon 0).jobs.map
        (NativeMixedForestBudget.bill q P D delta epsilon 0 (offers q limit))).sum :=
  NativeMixedForestBudget.actual q P delta epsilon limit delta positive 0 (offers q limit) compare

def solve (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat) (compare : DecidableLE ℝ) :
    OutputChecker.Arrays n m ℝ≥0 :=
  finish (ExecutableFrontend.sourceMask es s).quotient limit compare

theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat) (compare : DecidableLE ℝ) :
    OutputChecker.check (solve es s limit compare) s=true :=
  checked (ExecutableFrontend.sourceMask es s).quotient limit compare

end UndirectedSSSP.NativeMixedGraftSolve
