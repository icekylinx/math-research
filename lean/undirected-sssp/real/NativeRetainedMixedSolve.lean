import NativeRetainedQuotedSolve
import NativeMixedGraftSolve

/-! The mixed itinerary inventory drives the retained physical solver. The
all-depth failed-probe total uses the ordered entries that this solver opens. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeRetainedMixedSolve
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftPassivePrices (delta epsilon positive)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "D" => NativeGraftWords.forest q limit delta positive
local notation "R" => NativeMixedGraftSolve.routing q limit
local notation "O" => NativeMixedGraftSolve.offers q limit

def finish (compare : DecidableLE ℝ) := NativeRetainedQuotedSolve.finish q limit R compare

theorem checked (compare : DecidableLE ℝ) : OutputChecker.check (finish q limit compare) s=true :=
  NativeRetainedQuotedSolve.checked q limit R compare

def failures (compare : DecidableLE ℝ) : Nat :=
  let out := NativeRetainedQuotedAgenda.run q P D delta epsilon 0 R compare
  (out.opened.map (NativeMixedForestBudget.entry q P D delta epsilon 0 O)).sum

theorem failed_bound (compare : DecidableLE ℝ) :
    (failures q limit compare:ℝ)≤70*((104576*q.addresses.size:Nat):ℝ)+
      48*((NativeMemoryRegistration.raw q P D delta epsilon 0).jobs.map
        (NativeMixedForestBudget.bill q P D delta epsilon 0 O)).sum := by
  have entries := (NativeRetainedQuotedAgenda.actual q P D delta epsilon 0 R compare).1
  simp only [failures,entries]
  exact NativeMixedGraftSolve.failed_bound q limit compare

def solve (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat) (compare : DecidableLE ℝ) : OutputChecker.Arrays n m ℝ≥0 :=
  finish (ExecutableFrontend.sourceMask es s).quotient limit compare

theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat) (compare : DecidableLE ℝ) :
    OutputChecker.check (solve es s limit compare) s=true :=
  checked (ExecutableFrontend.sourceMask es s).quotient limit compare

end UndirectedSSSP.NativeRetainedMixedSolve
