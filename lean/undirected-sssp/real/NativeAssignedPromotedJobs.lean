import NativeAssignedRegularCoverage
import NativePromotedMemoryJobs

/-! Build the source-seeded memory job with both actual adjustments.
The sparse body planner starts at a callback read from the assigned-LCA
root bank. Its equal-unit promotion and sixteen-lane expansion then supply
the final physical clock, original-edge register, and inverse callbacks. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeAssignedPromotedJobs
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster enabled orderedRoster roster_exact orderedRoster_members)
open NativeMemoryCopies (drop)
open NativeMarkedFiberJobs (slots live table)
open NativeFiberJobs (Family)
open NativeCappedForest (ClockTree)
open OrderedCuts (original Location)
open NativeCopiedRows (Copy Registered)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (slots D.count D.names)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (large : 1≤p.guard)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "missing" => NativeFiberJobs.source q seed
local notation "oldFrames" => NativeAssignedRegularForest.frame D missing G δ p.guard inside dp large
local notation "first" => NativeAssignedRegularExecution.family q p D δ seed inside dp large (fun _ => 0) (fun _ => 0)
local notation "first_eq" => NativeAssignedRegularExecution.installed q p D δ seed inside dp large (fun _ => 0) (fun _ => 0)

def start (a : Handle q D) := (first).clock (drop a)
local notation "sourceAt" => start q p D δ seed inside dp large

theorem original_root (a : Handle q D) : (sourceAt a).tree=
    (NativeMarkedFiberJobs.location D.count D.names D.fallback (drop a)).tree := by
  unfold start
  rw [first_eq]
  exact congrArg Location.tree (NativeAssignedRegularRegistration.old_key D.names D.fallback missing (drop a))

theorem root_valid (a : Handle q D) (on : enabled q p D a=true) : (sourceAt a).tree<D.count := by
  unfold start
  rw [first_eq]
  change (NativeAssignedRegularRegistration.whereAt D.names D.fallback missing
    (NativeAssignedRegularRegistration.key D.names (drop a))).tree<D.count
  rw [NativeAssignedRegularRegistration.old_key]
  exact (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback (drop a) (Bool.and_eq_true_iff.mp on).1).1

theorem height (i : Fin D.count) : BarrierOrder.HeightOrdered ((first).trees i.val) := by
  rw [first_eq]
  exact NativeBodyExtremes.ordered ((oldFrames i.val).ordered (D.shapes i)) ((oldFrames i.val).positive (D.positive i))

variable (η ν : ℝ)
local notation "ord" => height q p D δ seed inside dp large
abbrev sparse := NativeMemorySparsePlan.plan T M η sourceAt (roster q p D) ord
local notation "baseTarget" => sparse q p D δ seed inside dp large η
def targets (a : Handle q D) := NativePromotedMemoryPlan.target (baseTarget a)
local notation "wish" => targets q p D δ seed inside dp large η
abbrev request := NativeLaneForest.request ν sourceAt wish
local notation "pointer" => request q p D δ seed inside dp large η ν
abbrev requests := (orderedRoster q p D).map pointer
local notation "pool" => requests q p D δ seed inside dp large η ν
abbrev frames := NativePassiveForest.frames ν D.count pool
local notation "physical" => frames q p D δ seed inside dp large η ν
abbrev clock (a : Handle q D) := NativePassiveForest.physical ν D.count pool (pointer a)
local notation "point" => clock q p D δ seed inside dp large η ν

def family (np : 0<ν) : Family q.addresses.size (2*capacity q D) D.count where
  trees := NativeExtremeAnchors.trees' physical
  fibers := NativeExtremeAnchors.fibers physical (NativeLaneForest.anchors ν (NativeMemoryCopies.fibers (first).fibers))
  live := enabled q p D
  scope := fun a => AffordablePlacement.front (wish a).position.container
  bottom := NativeMemoryCopies.bottom M
  names := NativeFiberNameIndex.inverse (NativeExtremeAnchors.trees' physical) D.count (fun a => original (point a))
    ((roster q p D).filter fun a => a.role.role.real)
  widths := fun i => (physical i.val).positive (NativeLaneAnchors.positive _ np ((first).widths i))
  clock := point

theorem name_unique (a b : Handle q D) (active : enabled q p D a=true) (also : enabled q p D b=true)
    (prior : original (sourceAt a)=original (sourceAt b)) (bank : NativeLaneAnchors.code a=NativeLaneAnchors.code b) : a=b := by
  have left := (Bool.and_eq_true_iff.mp active).1
  have right := (Bool.and_eq_true_iff.mp also).1
  unfold start at prior
  rw [first_eq] at prior
  have old := NativeAssignedRegularCoverage.original_keys q p D δ seed inside dp large (drop a) (drop b) left right prior
  apply NativeLaneIdentity.unique T δ D.names D.count D.fallback a b left right _ bank
  exact congrArg (fun x => original (NativeRegularFiberExecution.moved T δ D.names x)) (NativeMarkedFiberJobs.key_inj D.trees old)

theorem unique (a b : Handle q D) (listed : a∈roster q p D) (also : b∈roster q p D)
    (same : original (point a)=original (point b)) : a=b := by
  have ln := ((roster_exact q p D a).mp listed).2
  have rn := ((roster_exact q p D b).mp also).2
  obtain ⟨prior,bank⟩ := NativePassiveForest.decode ν sourceAt wish (orderedRoster q p D)
    a b ((orderedRoster_members ..).mpr listed) ((orderedRoster_members ..).mpr also)
      (root_valid q p D δ seed inside dp large a ln) same
  exact name_unique q p D δ seed inside dp large a b ln rn prior bank

variable (np : 0<ν)
local notation "Y" => family q p D δ seed inside dp large η ν np

def program := NativeFiberJobs.layout q p Y δ (NativeMemoryCopies.pack seed 0)
local notation "jobs" => program q p D δ seed inside dp large η ν np

theorem covers (a : Handle q D) (active : enabled q p D a=true) (real : NativeBaseJobs.real T a.role=true) :
    NativeCopiedAdmission.Covers jobs a := by
  let root : Fin D.count := ⟨(point a).tree,root_valid q p D δ seed inside dp large a active⟩
  apply NativeFiberJobs.covers q p Y δ (NativeMemoryCopies.pack seed 0) a root (point a).site
  apply (NativeFiberJobs.handle_iff Y T root (point a).site a).mpr
  refine ⟨?_,active,real,rfl⟩
  apply NativeFiberNameIndex.finds
  · intro x hx y hy eq
    exact unique q p D δ seed inside dp large η ν x y (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 eq
  · obtain ⟨isReal,listed⟩ := Bool.and_eq_true_iff.mp real
    exact List.mem_filter.mpr ⟨(roster_exact q p D a).mpr ⟨(NativeRoles.ticket_iff ..).mpr (List.contains_iff_mem.mp listed),active⟩,isReal⟩
  · rfl

theorem registered (row : Registered (HardeningPipeline.edges q.numerical) (2*capacity q D)) :
    (jobs).permits row=NativeOldRegistration.permits (NativeMemoryCopies.fibers (table D.count D.names D.fallback)) δ p.guard T row := by
  have pass := NativeLaneForest.permits ν (first).fibers physical δ p.guard T row
  change NativeOldRegistration.permits _ _ _ _ _=_
  apply pass.trans
  rw [first_eq]
  exact NativeExtremeAnchors.test_exact oldFrames _ _ _

theorem lookup (a : Handle q D) (listed : a∈roster q p D) (j : Fin (geometry q p).bodyCount)
    (owned : ((T).get a.site).body=some j) {front : Bool} (mode : NativeMemoryTargets.direction a.role.role=some front) :
    let old := sourceAt a
    let root : Fin D.count := ⟨old.tree,root_valid q p D δ seed inside dp large a ((roster_exact q p D a).mp listed).2⟩
    ∃(v : NativeVirtualTree.View ((first).trees old.tree)) (x : MarkTree.Site v.tree),
      v.site x=old.site ∧ (wish a).position=NativePromotedBodyTargets.lookup v (ord root) x
        (NativeMemoryTargets.budget M η a) front (IndexedAffordablePlacement.prepare x) := by
  intro old root
  obtain ⟨v,x,_,_,atX,_,found,_⟩ := NativeMemoryPlan.computes T M η sourceAt (roster q p D) ord a listed j owned root.isLt mode
  refine ⟨v,x,atX,?_⟩
  rw [targets,NativePromotedMemoryPlan.target_position,NativeMemorySparsePlan.position,found,NativePromotedMemoryJobs.lookup_position]

end UndirectedSSSP.NativeAssignedPromotedJobs
