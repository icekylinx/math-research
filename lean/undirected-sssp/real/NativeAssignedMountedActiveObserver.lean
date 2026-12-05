import NativeAssignedMountedTerminals
import NativeMemoryActiveObserver

/-! A callback in the actual promoted front container can replace its
named sentinel on a strictly forward zero-price active move. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace UndirectedSSSP.NativeAssignedMountedActiveObserver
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

theorem front (a : Handle q D) (listed : a∈roster q p D) (j : Fin (G).bodyCount)
    (owned : ((T).get a.site).body=some j) (active : direction a.role.role=some true) :
    ((ptr) a).position.tick=(scope_) a := by
  obtain ⟨v,x,_,found⟩ := NativeAssignedPromotedJobs.lookup q p D δ seed inside dp guard η a listed j owned active
  change ((wish) a).position.tick=AffordablePlacement.front ((wish) a).position.container
  rw [found]
  have at_ {t : NativeCappedForest.ClockTree} (c : AffordablePlacement.Container t) (u : MarkTree.Site t) (h : c.Holds u) :
      (NativePhysicalExtremes.extreme true c u h).tick=
        AffordablePlacement.front (NativePhysicalExtremes.extreme true c u h).container := by
    have coords := NativePhysicalExtremes.extreme_coords true c u h
    rw [coords.1,coords.2]
    rfl
  unfold NativePromotedBodyTargets.lookup
  exact at_ _ _ _

theorem actual (a x y : Handle q D) (listed : a∈roster q p D) (named : x∈roster q p D)
    (head : y∈roster q p D) (j : Fin (G).bodyCount)
    (oa : ((T).get a.site).body=some j) (ox : ((T).get x.site).body=some j) (oy : ((T).get y.site).body=some j)
    (da : direction a.role.role=some true) (dx : direction x.role.role=some true) (dy : direction y.role.role=some true)
    (home : ((point) a).tree=((point) x).tree) (same : (scope_) a=(scope_) x)
    (apart : (scope_) x≠(scope_) y)
    (zero : test 0 ((point) x) ((point) y)=true) : test 0 ((point) a) ((point) y)=true := by
  have valid := NativeAssignedPromotedJobs.root_valid q p D δ seed inside dp guard x
    ((NativeMemoryJobs.roster_exact q p D x).mp named).2
  let root : Fin D.count := ⟨((before) x).tree,valid⟩
  have aa := front q p D δ seed inside dp guard η a listed j oa da
  have xx := front q p D δ seed inside dp guard η x named j ox dx
  have yy := front q p D δ seed inside dp guard η y head j oy dy
  apply NativeMemoryActiveObserver.substitute (frame) (μpos) ((ptr) a) ((ptr) x) ((ptr) y)
    ((first_).widths root) home (aa.trans (same.trans xx.symm))
    (fun eq => apart (xx.symm.trans (eq.trans yy))) _ zero
  intro equal
  have eq := NativeAssignedPromotedJobs.unique q p D δ seed inside dp guard η (μ) x y named head equal
  exact apart (congrArg (scope_) eq)

end UndirectedSSSP.NativeAssignedMountedActiveObserver
