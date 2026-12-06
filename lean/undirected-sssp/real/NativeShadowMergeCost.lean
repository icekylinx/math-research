import NativeShadowMerge
import NativeMergeCost

/-! The actual integer-key shadow stream inherits the full-compression
amortized bound. No real comparisons are used in its integer buckets. -/
noncomputable section
namespace UndirectedSSSP.NativeShadowMergeCost
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowMerge (records levels)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "H" => (NativeRadialCompiler.referenceGraph q).reference.index.size
local notation "P" => H+V+V

def run (limit : Nat) := NativeMergeCost.build (NativeIntegerMerge.ordered (levels q limit) (records q limit))

theorem exact (limit : Nat) : (run q limit).1=NativeShadowMerge.build q limit := NativeMergeCost.exact _

theorem parent_reads (limit : Nat) : (run q limit).2≤784*N+P*(Accounting.L P+3) := by
  have bound := NativeMergeCost.bucket_reads (levels q limit) (records q limit)
  have rows := NativeShadowMerge.record_count q limit
  change (run q limit).2≤_ at bound
  omega

theorem node_count : P≤65*N := by
  have hosts := (NativeRadialCompiler.referenceGraph q).reference.index.size_le
  omega

end UndirectedSSSP.NativeShadowMergeCost
