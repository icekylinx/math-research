import NativeRetainedQuotedSolve
import NativeMountedMixedOffers

/-! Recover the original distances and predecessor edge identifiers from the
retained clock execution on the copy-aware normalized ordinary forest. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedRetainedSolve
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftPassivePrices (delta epsilon positive)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "p" => NativeRadialCompiler.parameters q.addresses.size
local notation "D" => NativeMountedCopyMemory.run q limit delta positive
local notation "fees" => NativeMemoryGraft.prices q delta
local notation "roots" => NativeGraftedClocks.run q limit delta
local notation "route" => NativeMountedMixedOffers.route fees roots positive epsilon

def finish (compare : DecidableLE ℝ) : OutputChecker.Arrays n m ℝ≥0 :=
  NativeRetainedQuotedSolve.recover q p D delta epsilon 0 route compare

theorem checked (compare : DecidableLE ℝ) : OutputChecker.check (finish q limit compare) s=true :=
  NativeRetainedQuotedSolve.checked q (.mounted limit) route compare

def solve (edges : InputEdges n m ℝ≥0) (source : Fin n) (limit : Nat) (compare : DecidableLE ℝ) :=
  finish (ExecutableFrontend.sourceMask edges source).quotient limit compare

theorem solve_checked (edges : InputEdges n m ℝ≥0) (source : Fin n) (limit : Nat) (compare : DecidableLE ℝ) :
    OutputChecker.check (solve edges source limit compare) source=true :=
  checked (ExecutableFrontend.sourceMask edges source).quotient limit compare

end UndirectedSSSP.NativeMountedRetainedSolve
