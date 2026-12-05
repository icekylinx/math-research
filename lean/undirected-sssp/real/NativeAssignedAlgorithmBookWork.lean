import NativeAssignedAlgorithmCounts
import NativePreparedQuotedRunCounts

/-! The actual input-facing home run's activation tests, chronological
ticks and serial-delimited archive updates. Scalar-offer volume remains
an explicit obligation in the operation total. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedAlgorithmBookWork
open scoped NNReal
open ExecutableFrontend (InputEdges)
variable {n m : Nat} (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat)
local notation "q" => (ExecutableFrontend.sourceMask es s).quotient
local notation "P" => NativeRadialCompiler.parameters (q).addresses.size
local notation "D" => NativeAssignedGraftChoice.forest (q) limit
local notation "cfg" => NativeAssignedGraftChoice.configuration (q) limit
local notation "L" => NativeAssignedGraftChoice.layout (q) limit
local notation "route" => NativeAssignedAlgorithm.routes es s limit
variable (compare : DecidableLE ℝ)
local notation "out" => NativeAssignedAlgorithm.run es s limit compare

theorem ticks :
    (out).book.next=(NativeAssignedAlgorithmCounts.events es s limit compare).length := by
  rw [(NativeAssignedAlgorithm.archive es s limit compare).2,NativeAssignedAlgorithmCounts.reference]
  exact NativePreparedQuotedRunCounts.callback_ticks (q) (P) (D) (cfg) (route) compare

theorem callback_ticks : (out).book.next≤512*n := by
  rw [ticks]
  exact NativeAssignedAlgorithmCounts.input_callbacks es s limit compare

theorem checks : (out).checks≤1556*n := by
  rw [(out).tested]
  exact (NativePreparedQuotedRunCounts.jobs (q) (P) (D) (cfg)).trans
    ((NativeAssignedAlgorithmCounts.roots es s limit).trans (Nat.mul_le_mul_left 1556 (q).addresses.size_le))

theorem opened : (out).opened.length≤1556*n := by
  rw [(NativeAssignedAlgorithm.archive es s limit compare).1]
  exact (NativePreparedQuotedRunCounts.entered (q) (P) (D) (cfg) (route) compare).trans
    ((NativeAssignedAlgorithmCounts.roots es s limit).trans (Nat.mul_le_mul_left 1556 (q).addresses.size_le))

theorem writes : (out).writes=(out).book.offers.length := by
  have growth := (out).growth
  simpa only [GraphForest.initial,List.length_nil,Nat.add_zero] using growth.symm

theorem serial : (out).serialChecks≤(out).book.offers.length+1556*n := by
  have inspected := (out).examined
  rw [writes] at inspected
  exact inspected.trans (Nat.add_le_add_left (opened es s limit compare) _)

theorem archive :
    (out).checks+(out).serialChecks+(out).writes≤3112*n+2*(out).book.offers.length := by
  have activation := checks es s limit compare
  have inspected := serial es s limit compare
  rw [writes]
  omega

end UndirectedSSSP.NativeAssignedAlgorithmBookWork
