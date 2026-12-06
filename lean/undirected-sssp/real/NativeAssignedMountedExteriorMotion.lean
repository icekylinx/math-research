import NativeAssignedMountedAliasMotion

/-! An actual exterior entry moves to the rear. Only the emitting
callback's promoted displacement is charged to the entry payment. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2600000
namespace UndirectedSSSP.NativeAssignedMountedExteriorMotion
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryCopies (old)
open NativeCopiedRows (register)
open NativeMemoryOperating (currentRow)
open NativeOldRegistration (base test)
open NativeLanePointers (origin)
open NativeMemoryTargets (direction)
open OrderedCuts (original)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count)
  (dp : 0≤δ) (guard : 1≤p.guard) (η : ℝ)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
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

theorem actual (r : currentRow q D)
    (registered : r∈register (ops) (assigned).placement (assigned).permits)
    (a : Handle q D) (role : base a.role=base r.tail.role) (slot : old a.slot=old r.tail.slot)
    (rear : direction r.head.role.role=some false)
    (allow : ℝ) (cap : ((ptr) a).position.container.height≤allow) :
    test (max (NativeDelays.operation δ p.guard (T) r.op).work allow)
      ((point) a) ((point) r.head)=true := by
  obtain ⟨_,onA,onB,_,_⟩ := (NativeCopiedRows.register_exact ..).mp registered
  have equal := NativeAssignedMountedTerminals.old_base q p D δ seed inside dp guard a r.tail role slot
  have paid := NativeAssignedMountedRows.first q p D δ seed inside dp guard η r registered
  have apart := NativeAssignedMountedRows.apart q p D δ seed inside dp guard r onA onB
  rw [←equal,←NativeAssignedMountedMotion.origin_eq q p D δ seed inside dp guard η a,
    ←NativeAssignedMountedMotion.origin_eq q p D δ seed inside dp guard η r.head] at paid
  have separate : original (origin ((ptr) a))≠original (origin ((ptr) r.head)) := by
    rw [NativeAssignedMountedMotion.origin_eq,NativeAssignedMountedMotion.origin_eq,equal]
    exact apart
  have valid : ((before) a).tree<D.count := by
    rw [equal]
    exact NativeAssignedPromotedJobs.root_valid q p D δ seed inside dp guard r.tail onA
  let root : Fin D.count := ⟨((before) a).tree,valid⟩
  have nn := NativeDelays.row_work_nonneg dp p.guard r.op.tail.role r.op.head.role
    ((T).get r.op.tail.site) ((T).get r.op.head.site) ((E).get r.op.id).weight
      (NativeDelays.cached_beta_nonneg (G) _)
  exact NativeMemoryExteriorMotion.incoming (frame) (μpos) ((ptr) a) ((ptr) r.head)
    ((first_).widths root) (NativeAssignedMountedMotion.hierarchy q p D δ seed inside dp guard root)
    separate _ nn paid allow cap
    (NativeAssignedMountedMotion.rear q p D δ seed inside dp guard η r.head rear)

end UndirectedSSSP.NativeAssignedMountedExteriorMotion
