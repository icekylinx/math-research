import NativeAssignedMountedTerminals
import NativeMemorySharedScope

/-! The actual promoted shared container supports both catch-up comparisons
between a virtual receipt, the current observer, and its named sentinel. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace UndirectedSSSP.NativeAssignedMountedSharedScope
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

theorem actual (ep : 0≤η) (x c y : Handle q D) (listed : x∈roster q p D)
    (roles : base x.role=base y.role) (slot : NativeMemoryCopies.old x.slot=NativeMemoryCopies.old y.slot)
    (home : ((point) c).tree=((point) y).tree) (shared : (scope_) c=(scope_) y) :
    let fee := max (μ) (2*η*radius G y.site)
    test fee ((point) x) ((point) c)=true ∧ test fee ((point) c) ((point) y)=true := by
  have valid := NativeAssignedPromotedJobs.root_valid q p D δ seed inside dp guard x
    ((NativeMemoryJobs.roster_exact q p D x).mp listed).2
  let root : Fin D.count := ⟨((before) x).tree,valid⟩
  have sites : x.site=y.site :=
    (congrArg NativeRoles.Address.site roles : (base x.role).site=(base y.role).site)
  have left := NativeAssignedMountedMotion.amount q p D δ seed inside dp guard η ep x
  rw [sites] at left
  apply NativeMemorySharedScope.pair (frame) (μpos) ((ptr) x) ((ptr) c) ((ptr) y)
    ((first_).widths root) (NativeAssignedMountedMotion.hierarchy q p D δ seed inside dp guard root)
  · rw [NativeAssignedMountedMotion.origin_eq,NativeAssignedMountedMotion.origin_eq]
    exact NativeAssignedMountedTerminals.old_base q p D δ seed inside dp guard x y roles slot
  · exact home
  · exact shared
  · exact mul_nonneg (by linarith) (NNReal.coe_nonneg _)
  · exact left
  · exact NativeAssignedMountedMotion.amount q p D δ seed inside dp guard η ep y

end UndirectedSSSP.NativeAssignedMountedSharedScope
