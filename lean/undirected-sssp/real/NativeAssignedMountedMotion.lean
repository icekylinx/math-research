import NativeAssignedMountedRows

/-! Pay the promoted representatives and retain the first-pass clock at frozen
senders, including the exact working fee for a genuine host wake. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeAssignedMountedMotion
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryCopies (drop)
open NativeCopiedRows (Copy Registered register)
open NativeOldRegistration (test)
open OrderedCuts (original)
open NativeMemoryOperating (currentRow strip)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (guard : 1≤p.guard)
  (η : ℝ)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table (G)
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations (E) (T) p.guard
local notation "μ" => NativeMemoryRegistration.micro q
local notation "μpos" => NativeMemoryRegistration.micro_positive q
local notation "first_" => NativeAssignedRegularExecution.family q p D δ seed inside dp guard (fun _=>0) (fun _=>0)
local notation "firstJob" => NativeAssignedRegularExecution.program q p D δ seed inside dp guard (fun _=>0) (fun _=>0)
local notation "prior" => NativeMemoryRegistration.prior q p D δ seed
local notation "assigned" => NativeAssignedPromotedJobs.program q p D δ seed inside dp guard η (μ) (μpos)
local notation "before" => NativeAssignedPromotedJobs.start q p D δ seed inside dp guard
local notation "ref_" => NativeMemoryRegistration.raw q p D δ η seed


open NativeLanePointers (Pointer origin placed)
open NativeMemoryTargets (direction)
open NativeEndpointMotion (Rear)
open NativeCappedForest (ClockTree)
open NativePhysicalExtremes (fixed)
open NativeScopedPlacements (anchor)
open MarkTree (Site)
local notation "firstEq" => NativeAssignedRegularExecution.installed q p D δ seed inside dp guard (fun _=>0) (fun _=>0)
local notation "oldFrames" => NativeAssignedRegularForest.frame D (NativeFiberJobs.source q seed) (G) δ p.guard inside dp guard
local notation "rawTarget" => NativeAssignedPromotedJobs.sparse q p D δ seed inside dp guard η
local notation "wish" => NativeAssignedPromotedJobs.targets q p D δ seed inside dp guard η
local notation "frame" => NativeAssignedPromotedJobs.frames q p D δ seed inside dp guard η (μ)
local notation "point" => NativeAssignedPromotedJobs.clock q p D δ seed inside dp guard η (μ)

private theorem fixed_side {t : ClockTree} (x : Site t) :
    NativePromotedMemoryPlan.side (fixed x)=none := by
  induction x with
  | vertex => rfl
  | left x ih | right x ih => exact ih

private theorem side {t : ClockTree} (v : Bool) (c : AffordablePlacement.Container t) (x : Site t) (h : c.Holds x) :
    NativePromotedMemoryPlan.side (NativePhysicalExtremes.extreme v c x h)=some v := by
  induction c with
  | here => cases v <;> rfl
  | left c ih | right c ih => cases x <;> first | exact ih _ h | contradiction

private theorem retainedHeight {t : ClockTree} (x : NativePhysicalExtremes.Position t) :
    (NativePromotedMemoryPlan.placed x).container.height=x.container.height := by
  unfold NativePromotedMemoryPlan.placed
  split
  · rfl
  · rw [(NativePhysicalExtremes.extreme_coords ..).1,NativePlateauHosts.retained]

private theorem late {t : ClockTree} (x : Site t) (p : NativePhysicalExtremes.Position t) (was : Rear x p) :
    Rear x (NativePromotedMemoryPlan.placed p) := by
  rcases was with rfl|⟨c,h,rfl⟩
  · exact Or.inl (by simp only [NativePromotedMemoryPlan.placed,fixed_side])
  · right
    rw [NativePromotedMemoryPlan.placed,side]
    dsimp only
    refine ⟨NativePlateauHosts.promote c,NativePlateauHosts.holds c x h,?_⟩
    exact NativePromotedMemoryPlan.extreme_congr _ _ _
      (congrArg NativePlateauHosts.promote (NativePhysicalExtremes.extreme_coords ..).1)
      (NativeScopedPlacements.moved_anchor ..)

def pointer (a : Handle q D) : Pointer (first_).trees :=
  ⟨((before) a).tree,((wish) a).position,NativeLaneAnchors.code a⟩
local notation "at_" => pointer q p D δ seed inside dp guard η

theorem origin_eq (a : Handle q D) : origin ((at_) a)=(before) a := by
  change OrderedCuts.Location.mk ((before) a).tree (anchor ((wish) a).position)=_
  rw [((wish) a).source]

theorem hierarchy (i : Fin D.count) : OrderedCuts.Hierarchy ((first_).trees i.val) := by
  rw [firstEq]
  exact ((oldFrames) i.val).ordered (D.shapes i)

private theorem base_amount (ep : 0≤η) (a : Handle q D) :
    ((rawTarget) a).position.container.height≤2*η*NativeBodyMemory.radius (G) a.site := by
  have budget := NativeMemoryRegistration.allowance q p D η ep a
  apply le_trans _ budget.2
  rw [NativeMemorySparsePlan.position]
  unfold NativeMemoryPlan.plan
  dsimp only
  split
  · exact NativeEndpointMotion.target_height _ _ _ _ _ budget.1
  · exact (NativeEndpointMotion.fixed_height _).le.trans budget.1

theorem amount (ep : 0≤η) (a : Handle q D) : ((at_) a).position.container.height≤2*η*NativeBodyMemory.radius (G) a.site := by
  let base := (rawTarget) a
  have eq := congrArg (fun z => z.container.height) (NativePromotedMemoryPlan.target_position base)
  exact (eq.trans (retainedHeight base.position)).le.trans (base_amount q p D δ seed inside dp guard η ep a)

theorem stationary (a : Handle q D) (dir : direction a.role.role=none) :
    ((at_) a).position=fixed (anchor ((at_) a).position) := by
  let base := (rawTarget) a
  have side : base.position=fixed ((before) a).site := by
    dsimp only [base]
    rw [NativeMemorySparsePlan.position]
    unfold NativeMemoryPlan.plan
    dsimp only
    split
    · rw [dir];exact NativeEndpointMotion.target_fixed ..
    · rfl
  change (NativePromotedMemoryPlan.target base).position=fixed (anchor (NativePromotedMemoryPlan.target base).position)
  rw [NativePromotedMemoryPlan.target_position,NativePromotedMemoryPlan.kept,side]
  simp only [NativePromotedMemoryPlan.placed,fixed_side,NativeScopedPlacements.old_anchor]

theorem rear (a : Handle q D) (dir : direction a.role.role=some false) :
    Rear (anchor ((at_) a).position) ((at_) a).position := by
  let base := (rawTarget) a
  have last : Rear ((before) a).site base.position := by
    dsimp only [base]
    rw [NativeMemorySparsePlan.position]
    unfold NativeMemoryPlan.plan
    dsimp only
    split
    · rw [dir];exact NativeEndpointMotion.target_rear ..
    · exact Or.inl rfl
  change Rear (anchor (NativePromotedMemoryPlan.target base).position) (NativePromotedMemoryPlan.target base).position
  rw [NativePromotedMemoryPlan.target_position,NativePromotedMemoryPlan.kept,base.source]
  exact late _ _ last

theorem edge (ep : 0≤η) (r : currentRow q D) (issued : r∈register (ops) (assigned).placement (assigned).permits) :
    test (max (NativeDelays.operation δ p.guard (T) r.op).work
      (max (2*η*NativeBodyMemory.radius (G) r.tail.site) (2*η*NativeBodyMemory.radius (G) r.head.site)))
      ((point) r.tail) ((point) r.head)=true := by
  obtain ⟨_,onA,onB,_,_⟩ := (NativeCopiedRows.register_exact ..).mp issued
  let i : Fin D.count := ⟨((before) r.tail).tree,NativeAssignedPromotedJobs.root_valid q p D δ seed inside dp guard r.tail onA⟩
  have paid := NativeAssignedMountedRows.first q p D δ seed inside dp guard η r issued
  have apart := NativeAssignedMountedRows.apart q p D δ seed inside dp guard r onA onB
  rw [←origin_eq q p D δ seed inside dp guard η r.tail,←origin_eq q p D δ seed inside dp guard η r.head] at paid apart
  have nonnegative := NativeDelays.row_work_nonneg dp p.guard r.op.tail.role r.op.head.role
    ((T).get r.op.tail.site) ((T).get r.op.head.site) ((E).get r.op.id).weight (NativeDelays.cached_beta_nonneg (G) _)
  exact NativeLanePointers.paid (frame) (μpos) ((at_) r.tail) ((at_) r.head) ((first_).widths i)
    (hierarchy q p D δ seed inside dp guard i) apart _ nonnegative paid _ _
    (amount q p D δ seed inside dp guard η ep r.tail) (amount q p D δ seed inside dp guard η ep r.head)

theorem frozen (r : currentRow q D) (issued : r∈register (ops) (assigned).placement (assigned).permits)
    (fixedTail : direction r.tail.role.role=none) (lateHead : direction r.head.role.role=some false) :
    test (NativeDelays.operation δ p.guard (T) r.op).work ((point) r.tail) ((point) r.head)=true := by
  obtain ⟨_,onA,onB,_,_⟩ := (NativeCopiedRows.register_exact ..).mp issued
  let i : Fin D.count := ⟨((before) r.tail).tree,NativeAssignedPromotedJobs.root_valid q p D δ seed inside dp guard r.tail onA⟩
  have paid := NativeAssignedMountedRows.first q p D δ seed inside dp guard η r issued
  have apart := NativeAssignedMountedRows.apart q p D δ seed inside dp guard r onA onB
  rw [←origin_eq q p D δ seed inside dp guard η r.tail,←origin_eq q p D δ seed inside dp guard η r.head] at paid apart
  exact NativeLanePointers.incoming (frame) (μpos) ((at_) r.tail) ((at_) r.head) ((first_).widths i)
    (hierarchy q p D δ seed inside dp guard i) apart _ paid
    (stationary q p D δ seed inside dp guard η r.tail fixedTail) (rear q p D δ seed inside dp guard η r.head lateHead)

theorem hook (wake : NativeRoles.Wake q.addresses.size) (generated : wake∈NativeRoles.wakes (T))
    (j k : Fin (capacity q D))
    (host : NativeMarkedFiberJobs.live D.count D.names ⟨⟨wake.host,.hard⟩,j⟩=true)
    (guest : NativeMarkedFiberJobs.live D.count D.names ⟨⟨wake.guest,.late⟩,k⟩=true)
    (paid : test (NativeDelays.hook δ (T) wake).barrier
      (NativeMarkedFiberJobs.location D.count D.names D.fallback ⟨⟨wake.host,.hard⟩,j⟩)
      (NativeMarkedFiberJobs.location D.count D.names D.fallback ⟨⟨wake.guest,.late⟩,k⟩)=true) :
    let x := NativeMemoryCopies.lift (⟨⟨wake.host,.hard⟩,j⟩ : Copy q.addresses.size (capacity q D)) 0
    let y := NativeMemoryCopies.lift (⟨⟨wake.guest,.late⟩,k⟩ : Copy q.addresses.size (capacity q D)) 0
    test (δ*wake.beta) ((point) x) ((point) y)=true := by
  intro x y
  let a : Copy q.addresses.size (capacity q D) := ⟨⟨wake.host,.hard⟩,j⟩
  let b : Copy q.addresses.size (capacity q D) := ⟨⟨wake.guest,.late⟩,k⟩
  have hx : drop x=a := NativeMemoryCopies.drop_lift ..
  have hy : drop y=b := NativeMemoryCopies.drop_lift ..
  have pay0 := NativeAssignedRegularExecution.hook q p D δ seed inside dp guard (fun _=>0) (fun _=>0) wake generated j k host guest paid
  have work : test (δ*wake.beta) ((before) x) ((before) y)=true := by
    change test (δ*wake.beta) ((first_).clock (drop x)) ((first_).clock (drop y))=true
    rw [hx,hy]
    exact pay0
  have onX : NativeMarkedFiberJobs.live D.count D.names (drop x)=true := hx ▸ host
  have onY : NativeMarkedFiberJobs.live D.count D.names (drop y)=true := hy ▸ guest
  have separate : original ((before) x)≠original ((before) y) := by
    intro eq
    have old := NativeAssignedMountedRows.keys q p D δ seed inside dp guard x y onX onY eq
    rw [hx,hy] at old
    have left := (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback a host).2
    have right := (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback b guest).2
    rw [NativeMarkedFiberJobs.key_inj D.trees old] at left
    have role := congrArg (fun addr => addr.role) (Option.some.inj (left.symm.trans right))
    contradiction
  have bound : ((before) x).tree<D.count := by
    rw [NativeAssignedPromotedJobs.original_root,hx]
    exact (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback a host).1
  let i : Fin D.count := ⟨_,bound⟩
  rw [←origin_eq q p D δ seed inside dp guard η x,←origin_eq q p D δ seed inside dp guard η y] at separate work
  exact NativeLanePointers.incoming (frame) (μpos) ((at_) x) ((at_) y) ((first_).widths i)
    (hierarchy q p D δ seed inside dp guard i) separate _ work
    (stationary q p D δ seed inside dp guard η x rfl) (rear q p D δ seed inside dp guard η y rfl)

end UndirectedSSSP.NativeAssignedMountedMotion
