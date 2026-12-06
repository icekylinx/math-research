import NativeAssignedMountedScopes
import NativeMemoryRadiusOrder

/-! Strictly increasing radii for two virtual tickets of the same soft body
imply forward physical order in their shared rear container. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAssignedMountedRear
open scoped NNReal
open NativePhysicalExtremes (Position extreme site)
open NativeCappedForest (ClockTree)
open NativeLaneAnchors (tree point lift)
open NativeLaneForest (Request)
open NativePassiveForest (frames physical virtual)
open NativeScopedPlacements (anchor)
open NativeOldRegistration (test)
open OrderedCuts (rank)
open AffordablePlacement (front)
open NativeMemoryRear (Rear)
open NativePassiveSequence (Ordered)
open CompleteNativeGrid (PositiveWidths)

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativeMemoryTargets (direction)
open NativeBodyMemory (radius)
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
local notation "assigned" => NativeAssignedPromotedJobs.program q p D δ seed inside dp guard η (μ) (μpos)
local notation "before" => NativeAssignedPromotedJobs.start q p D δ seed inside dp guard
local notation "ref_" => NativeMemoryRegistration.raw q p D δ η seed


open NativeMemoryOperating (currentRow strip)
open NativeLanePointers (Pointer origin placed)
open NativeMemoryTargets (direction)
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


local notation "at_" => NativeAssignedMountedMotion.pointer q p D δ seed inside dp guard η
local notation "order_" => NativeAssignedPromotedJobs.height q p D δ seed inside dp guard
local notation "M" => NativeBodyMemory.fromGeometry (G)
local notation "pool" => NativeMemoryJobs.roster q p D
local notation "target" => NativeAssignedPromotedJobs.targets q p D δ seed inside dp guard η
local notation "req" => NativeAssignedPromotedJobs.request q p D δ seed inside dp guard η (μ)
local notation "requests_" => NativeAssignedPromotedJobs.requests q p D δ seed inside dp guard η (μ)
local notation "scope_" => NativeAssignedMountedScopes.scope q p D δ seed inside dp guard η

theorem endOf (a : Handle q D) (mem : a∈roster q p D) (j : Fin (geometry q p).bodyCount)
    (owner : ((T).get a.site).body=some j) (mode : direction a.role.role=some false) :
    Rear ((target) a).position := by
  obtain ⟨v,x,_,found⟩ := NativeAssignedPromotedJobs.lookup q p D δ seed inside dp guard η a mem j owner mode
  rw [found]
  exact ⟨_,_,_,rfl⟩

theorem bounded (x y : Handle q D) (xm : x∈roster q p D) (ym : y∈roster q p D)
    (i j : Fin (geometry q p).bodyCount) (ox : ((T).get x.site).body=some i) (oy : ((T).get y.site).body=some j)
    (modeX : direction x.role.role=some false) (modeY : direction y.role.role=some false)
    (root : ((before) x).tree=((before) y).tree) (group : (scope_) x=(scope_) y) (virt : x.role.role.real=false) :
    test (if y.role.role.real then 0 else (μ)) ((point) x) ((point) y)=true := by
  have h := NativeMemoryRear.pair (μ) (μpos) D.count (requests_) ((before) x).tree ((before) y).tree
    ((target) x).position ((target) y).position (NativeLaneAnchors.code x) (NativeLaneAnchors.code y)
    (endOf q p D δ seed inside dp guard η x xm i ox modeX) (endOf q p D δ seed inside dp guard η y ym j oy modeY)
    root group (by simp [NativePassiveForest.virtual_code,virt])
  rw [NativePassiveForest.virtual_code] at h
  unfold NativeAssignedPromotedJobs.clock NativeAssignedPromotedJobs.request NativeLaneForest.request
  cases bit : y.role.role.real <;> simpa only [bit,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] using h

theorem order (x y : Handle q D) (xm : x∈roster q p D) (ym : y∈roster q p D) (j : Fin (geometry q p).bodyCount)
    (ox : (G).owner.get x.site=some j) (oy : (G).owner.get y.site=some j)
    (vx : x.role.role.real=false) (vy : y.role.role.real=false) (lt : radius (G) x.site<radius (G) y.site) :
    Ordered (requests_) ((req) x) ((req) y) := by
  have inject (a b : Handle q D) (ha : a∈roster q p D) (hb : b∈roster q p D) (eq : (req) a=(req) b) : a=b :=
    NativeAssignedPromotedJobs.unique q p D δ seed inside dp guard η (μ) a b ha hb (congrArg (fun v => OrderedCuts.original
      (NativePassiveForest.physical (μ) D.count (requests_) v)) eq)
  apply List.pairwise_map.mpr
  apply (NativePassiveRoster.order (G) (NativeMemoryJobs.physicalRoster q p D)).imp_of_mem
  intro a b ha hb before_ ay bx
  have aeq := inject a y ((NativeMemoryJobs.orderedRoster_members ..).mp ha) ym ay
  have beq := inject b x ((NativeMemoryJobs.orderedRoster_members ..).mp hb) xm bx
  subst a
  subst b
  exact lt.not_ge (before_ j oy ox vy vx)

theorem increasing (x y : Handle q D) (xm : x∈roster q p D) (ym : y∈roster q p D)
    (j : Fin (geometry q p).bodyCount) (ox : (G).owner.get x.site=some j) (oy : (G).owner.get y.site=some j)
    (modeX : direction x.role.role=some false) (modeY : direction y.role.role=some false)
    (root : ((before) x).tree=((before) y).tree) (group : (scope_) x=(scope_) y)
    (vx : x.role.role.real=false) (vy : y.role.role.real=false) (lt : radius (G) x.site<radius (G) y.site) :
    test 0 ((point) x) ((point) y)=true := by
  have valid := NativeAssignedPromotedJobs.root_valid q p D δ seed inside dp guard x ((NativeMemoryJobs.roster_exact q p D x).mp xm).2
  have widths := (NativeAssignedPromotedJobs.family q p D δ seed inside dp guard η (μ) (μpos)).widths ⟨_,valid⟩
  unfold NativeAssignedPromotedJobs.clock NativeAssignedPromotedJobs.request NativeLaneForest.request
  apply NativeMemoryRadiusOrder.pair (μ) D.count _ _ _ _ _ _ _
    (endOf q p D δ seed inside dp guard η x xm j (by simpa only [NativeRoles.table_read] using ox) modeX)
    (endOf q p D δ seed inside dp guard η y ym j (by simpa only [NativeRoles.table_read] using oy) modeY) root group
    (by simp [NativePassiveForest.virtual_code,vx]) (by simp [NativePassiveForest.virtual_code,vy])
    _ _ (order q p D δ seed inside dp guard η x y xm ym j ox oy vx vy lt) valid widths
  · exact List.mem_map_of_mem ((NativeMemoryJobs.orderedRoster_members ..).mpr xm)
  · exact List.mem_map_of_mem ((NativeMemoryJobs.orderedRoster_members ..).mpr ym)

end UndirectedSSSP.NativeAssignedMountedRear
