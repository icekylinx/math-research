import NativeAssignedMountedSharedScope
import NativeMemoryProxyCharge

/-! An actual observer in the selected launcher's promoted container
inherits its paid move, using the hierarchy of that same physical root. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace UndirectedSSSP.NativeAssignedMountedProxyCharge
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativeOldRegistration (test base)
open NativeMemoryTargets (direction)
open NativeBodyMemory (radius)
open NativeLanePointers (origin)
open OrderedCuts (original)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count)
  (dp : 0≤δ) (guard : 1≤p.guard) (η : ℝ)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations E T p.guard
local notation "μ" => NativeMemoryRegistration.micro q
local notation "μpos" => NativeMemoryRegistration.micro_positive q
local notation "first_" => NativeAssignedRegularExecution.family q p D δ seed inside dp guard (fun _=>0) (fun _=>0)
local notation "assigned" => NativeAssignedPromotedJobs.program q p D δ seed inside dp guard η (μ) (μpos)
local notation "before" => NativeAssignedPromotedJobs.start q p D δ seed inside dp guard
local notation "frame" => NativeAssignedPromotedJobs.frames q p D δ seed inside dp guard η (μ)
local notation "point" => NativeAssignedPromotedJobs.clock q p D δ seed inside dp guard η (μ)
local notation "ptr" => NativeAssignedMountedMotion.pointer q p D δ seed inside dp guard η
local notation "scope_" => NativeAssignedMountedScopes.scope q p D δ seed inside dp guard η
local notation "wish" => NativeAssignedPromotedJobs.targets q p D δ seed inside dp guard η

theorem actual (ep : 0≤η) (c x y : Handle q D) (named : x∈roster q p D)
    (same : ((point) c).tree=((point) x).tree) (shared : (scope_) c=(scope_) x)
    (fee : ℝ) (nn : 0≤fee) (paid : test fee ((point) x) ((point) y)=true) :
    test (max (max (μ) (2*η*radius G x.site)) fee) ((point) c) ((point) y)=true := by
  let start := max (μ) (2*η*radius G x.site)
  let charge := max start fee
  have within := (NativeAssignedMountedSharedScope.actual q p D δ seed inside dp guard η ep
    x c x named rfl rfl same shared).2
  have left := NativeMemoryShort.monotone (α:=start) ((μpos).le.trans (le_max_left ..))
    (le_max_left start fee) ((point) c) ((point) x) within
  have right := NativeMemoryShort.monotone nn (le_max_right start fee) _ _ paid
  have valid := NativeAssignedPromotedJobs.root_valid q p D δ seed inside dp guard x
    ((NativeMemoryJobs.roster_exact q p D x).mp named).2
  let root : Fin D.count := ⟨((before) x).tree,valid⟩
  have entered := NativeAssignedMountedMotion.hierarchy q p D δ seed inside dp guard root
  have order := ((frame) root.val).ordered (NativeLaneAnchors.ordered _ _ entered)
  apply NativeMemoryProxyCharge.chain ((point) c) ((point) x) ((point) y) _ same charge left right
  rw [same]
  exact order

end UndirectedSSSP.NativeAssignedMountedProxyCharge
