import NativeMemoryExteriorMotion

/-! A genuine donor may share a numbered old clock with a different callback.
The actual searched receiver and emitting callback pay their own moved heights. -/
noncomputable section
set_option maxHeartbeats 1900000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryAliasMotion
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativeLaneAnchors (tree)
open NativeLaneGeometry (physical)
open NativeLanePointers (Pointer origin placed)
open NativeScopedPlacements (anchor)
open NativePhysicalExtremes (fixed)
open NativeOldRegistration (test localTest base)
open NativeEndpointMotion (Rear)
open OrderedCuts (original Hierarchy)
open CompleteNativeGrid (PositiveWidths)
open ProxyCalendar.ObservedForest (barrier)
variable {trees : Nat→ClockTree} {ν : ℝ}

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (raw micro)
open NativeMemoryOperating (pointer currentRow)
open NativeMemoryTargets (direction)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations E T p.guard
local notation "clock" => NativeMemoryJobs.clock q p D
local notation "μ" => micro q

theorem actual (δ ε : ℝ) (dp : 0≤δ) (guard : 1≤p.guard) (shape : ∀i,Hierarchy (D.trees i))
    (sourceSlot : Fin (capacity q D)) (r : currentRow q D)
    (registered : r∈NativeCopiedRows.register ops (raw q p D δ ε sourceSlot).placement (raw q p D δ ε sourceSlot).permits)
    (a : Handle q D) (role : base a.role=base r.tail.role)
    (slot : NativeMemoryCopies.old a.slot=NativeMemoryCopies.old r.tail.slot)
    (X Y : ℝ) (left : (pointer q p D δ ε a).position.container.height≤X) (right : (pointer q p D δ ε r.head).position.container.height≤Y) :
    test (max (NativeDelays.operation δ p.guard T r.op).work (max X Y)) (clock δ ε μ a) (clock δ ε μ r.head)=true := by
  obtain ⟨_,onA,onB,_,_⟩ := (NativeCopiedRows.register_exact ..).mp registered
  have old := NativeMemoryTerminalBanks.old_base q p D δ a r.tail role slot
  have paid := NativeMemoryOperating.first q p D δ ε dp guard shape sourceSlot r registered
  rw [←old,←NativeMemoryOperating.origin_eq q p D δ ε a,←NativeMemoryOperating.origin_eq q p D δ ε r.head] at paid
  have apart := NativeRegularOrderedFrames.original_distinct q p (NativeMemoryFirstRoster.order D) D.names D.count D.fallback δ (NativeMemoryOperating.strip q D r)
    (Bool.and_eq_true_iff.mp onA).1 (Bool.and_eq_true_iff.mp onB).1
  have orig : original (origin (pointer q p D δ ε a))≠original (origin (pointer q p D δ ε r.head)) := by
    rw [NativeMemoryOperating.origin_eq,NativeMemoryOperating.origin_eq,old]
    exact apart
  let id := (NativeMemoryJobs.start q p D δ a).tree
  have valid : id<D.count := by
    unfold id
    rw [old]
    exact NativeMemoryJobs.root_valid q p D δ r.tail onA
  let i : Fin D.count := ⟨id,valid⟩
  exact NativeLanePointers.paid (NativeMemoryJobs.frames q p D δ ε μ) (NativeMemoryRegistration.micro_positive q) _ _
    ((NativeMemoryJobs.first q p D δ id).positive (D.positive i)) ((NativeMemoryJobs.first q p D δ id).ordered (D.shapes i))
    orig _ (NativeDelays.row_work_nonneg dp p.guard r.op.tail.role r.op.head.role ((T).get r.tail.site)
      ((T).get r.head.site) ((E).get r.op.id).weight (NativeDelays.cached_beta_nonneg G _)) paid X Y left right

end UndirectedSSSP.NativeMemoryAliasMotion
