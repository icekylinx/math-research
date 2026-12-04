import NativeMemoryTerminalBanks

/-! Replacing an exterior donor by the actual launcher at the same old
numbered base charges only the launcher's own displacement. The receiving
entry moves toward the rear and contributes no endpoint surcharge. -/
noncomputable section
set_option maxHeartbeats 1900000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryExteriorMotion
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

theorem incoming (f : ∀i,Frame (tree ν (trees i))) (np : 0<ν) (x y : Pointer trees)
    (widths : PositiveWidths (trees x.root)) (shape : Hierarchy (trees x.root))
    (apart : original (origin x)≠original (origin y)) (fee : ℝ) (nn : 0≤fee)
    (old : test fee (origin x) (origin y)=true) (allow : ℝ) (room : x.position.container.height≤allow)
    (late : Rear (anchor y.position) y.position) :
    test (max fee allow) (placed f x) (placed f y)=true := by
  obtain ⟨r,a,i⟩ := x
  obtain ⟨s,b,j⟩ := y
  by_cases same : r=s
  · subst s
    have distinct : anchor a≠anchor b := fun h => apart (Prod.ext rfl (congrArg OrderedCuts.rank h))
    have prior : localTest fee (anchor a) (anchor b)=true := by simpa [origin,test] using old
    have different : anchor a≠anchor (fixed (anchor b)) := by simpa only [NativeScopedPlacements.old_anchor] using distinct
    have pay := NativeEndpointMotion.across (f r) np widths shape a (fixed (anchor b)) i j different
    rw [NativeScopedPlacements.old_anchor,NativeEndpointMotion.fixed_height] at pay
    have bound := pay.trans (max_le ((NativeOldRegistration.localTest_barrier nn _ _).mp prior |>.trans (le_max_left fee allow))
      (max_le (room.trans (le_max_right _ _)) (nn.trans (le_max_left _ _))))
    have accepted := (NativeOldRegistration.localTest_barrier (nn.trans (le_max_left fee allow)) _ _).mpr bound
    have moved : localTest (max fee allow) (physical (f r) a i) (physical (f r) b j)=true := by
      let ordered := (f r).ordered (NativeLaneAnchors.ordered (trees r) ν shape)
      apply (NativeOldRegistration.localTest_exact ..).mpr
      apply (OrderedCuts.permits_iff ordered _ _).mpr
      exact (((OrderedCuts.permits_iff ordered _ _).mp ((NativeOldRegistration.localTest_exact ..).mp accepted))).trans
        (OrderedCuts.block_mono _ _ _ (NativeEndpointMotion.head_after (f r) np widths (anchor b) b j late))
    simpa [placed,test] using moved
  · have earlier : r<s := by
      simp [origin,test,same] at old
      exact of_decide_eq_true old
    simp [placed,test,same,earlier]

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
    (rear : direction r.head.role.role=some false) (allow : ℝ) (cap : (pointer q p D δ ε a).position.container.height≤allow) :
    test (max (NativeDelays.operation δ p.guard T r.op).work allow) (clock δ ε μ a) (clock δ ε μ r.head)=true := by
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
  exact incoming (NativeMemoryJobs.frames q p D δ ε μ) (NativeMemoryRegistration.micro_positive q) _ _
    ((NativeMemoryJobs.first q p D δ id).positive (D.positive i)) ((NativeMemoryJobs.first q p D δ id).ordered (D.shapes i))
    orig _ (NativeDelays.row_work_nonneg dp p.guard r.op.tail.role r.op.head.role ((T).get r.tail.site)
      ((T).get r.head.site) ((E).get r.op.id).weight (NativeDelays.cached_beta_nonneg G _)) paid allow cap
    (NativeMemoryOperating.rear q p D δ ε r.head rear)

end UndirectedSSSP.NativeMemoryExteriorMotion
