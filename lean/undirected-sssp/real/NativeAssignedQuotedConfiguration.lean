import NativePreparedQuotedLayout
import NativeAssignedMountedCoverage

/-! Install the assigned first pass and the promoted passive pass in the
same quoted runtime. The named callback completeness is proved from the
actual inverse directory built by that family. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeAssignedQuotedConfiguration
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count)
  (dp : 0≤δ) (large : 1≤p.guard) (η ν : ℝ) (np : 0<ν)
local notation "G" => geometry q p
local notation "missing" => NativeFiberJobs.source q seed
local notation "first" => NativeAssignedRegularExecution.family q p D δ seed inside dp large (fun _=>0) (fun _=>0)
local notation "frame" => NativeAssignedPromotedJobs.frames q p D δ seed inside dp large η ν
local notation "Y" => NativeAssignedPromotedJobs.family q p D δ seed inside dp large η ν np

def configuration : NativePreparedQuotedLayout.Configuration q p D where
  family := Y
  hierarchy := by
    intro i
    apply (frame i.val).ordered
    apply NativeLaneAnchors.ordered
    change OrderedCuts.Hierarchy ((first).trees i.val)
    rw [NativeAssignedRegularExecution.installed]
    exact (NativeAssignedRegularForest.frame D missing G δ p.guard inside dp large i.val).ordered (D.shapes i)
  complete := NativeAssignedMountedCoverage.named q p D δ seed inside dp large η ν np
  delta := δ
  sourceSlot := NativeMemoryCopies.pack seed 0

theorem actual :
    NativePreparedQuotedLayout.program q p D (configuration q p D δ seed inside dp large η ν np)=
      NativeAssignedPromotedJobs.program q p D δ seed inside dp large η ν np := rfl

end UndirectedSSSP.NativeAssignedQuotedConfiguration
