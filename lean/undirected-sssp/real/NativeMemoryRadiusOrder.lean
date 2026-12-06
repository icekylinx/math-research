import NativeMemoryRear
import NativePassiveSequence

/-! Strictly increasing radii for two virtual tickets of the same soft body
imply forward physical order in their shared rear container. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryRadiusOrder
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

theorem pair {ts : Nat → ClockTree} (ν : ℝ) (count : Nat) (pool : List (Request (fun i => tree ν (ts i))))
    (r s : Nat) (x : Position (ts r)) (y : Position (ts s)) (i j : Fin 16)
    (xRear : Rear x) (yRear : Rear y) (same : r=s) (group : front x.container=front y.container)
    (vx : virtual (16*rank (anchor x)+i.val)=true) (vy : virtual (16*rank (anchor y)+j.val)=true)
    (xa : (⟨r,lift ν x i⟩ : Request _)∈pool) (ya : (⟨s,lift ν y j⟩ : Request _)∈pool)
    (ord : Ordered pool ⟨r,lift ν x i⟩ ⟨s,lift ν y j⟩) (valid : r<count)
    (widths : PositiveWidths (frames ν count pool r).tree) :
    test 0 (physical ν count pool ⟨r,lift ν x i⟩) (physical ν count pool ⟨s,lift ν y j⟩)=true := by
  subst s
  obtain ⟨c,a,ha,rfl⟩ := xRear
  obtain ⟨d,b,hb,rfl⟩ := yRear
  rw [(NativePhysicalExtremes.extreme_coords ..).1,(NativePhysicalExtremes.extreme_coords ..).1] at group
  obtain rfl := NativePassiveContainers.front_injective group
  rw [NativeScopedPlacements.moved_anchor] at vx vy
  have ordered := NativePassiveSequence.rear ν ν (fun u => virtual (rank u)) (NativeLaneForest.localRows count pool r)
    c a b ha hb i j (by rwa [NativeLaneAnchors.rank_point]) (by rwa [NativeLaneAnchors.rank_point])
    (NativeLaneForest.localRows_mem count pool ⟨r,_⟩ xa valid) (NativeLaneForest.localRows_mem count pool ⟨r,_⟩ ya valid)
    (NativePassiveSequence.root count pool r _ _ ord)
  change (if h : r=r then _ else _)=true
  rw [dite_eq_left rfl]
  exact (NativeOldRegistration.localTest_exact ..).mpr ((NativeFiberRefinement.zero_iff _ widths _ _).mpr ordered)

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle roster orderedRoster start targets clock scope request)
open NativeMemoryRegistration (micro)
open NativeMemoryTargets (direction)
open NativeBodyMemory (radius)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G

theorem requests (δ ε ν : ℝ) (x y : Handle q D) (xm : x∈roster q p D) (ym : y∈roster q p D)
    (j : Fin (geometry q p).bodyCount) (ox : (G).owner.get x.site=some j) (oy : (G).owner.get y.site=some j)
    (vx : x.role.role.real=false) (vy : y.role.role.real=false) (lt : radius G x.site<radius G y.site) :
    Ordered (NativeMemoryJobs.requests q p D δ ε ν) (request q p D δ ε ν x) (request q p D δ ε ν y) := by
  let req := request q p D δ ε ν
  have inject (a b : Handle q D) (ha : a∈roster q p D) (hb : b∈roster q p D) (eq : req a=req b) : a=b :=
    NativeMemoryJobs.unique q p D δ ε ν a b ha hb (congrArg (fun v => OrderedCuts.original
      (physical ν D.count (NativeMemoryJobs.requests q p D δ ε ν) v)) eq)
  apply List.pairwise_map.mpr
  apply (NativePassiveRoster.order G (NativeMemoryJobs.physicalRoster q p D)).imp_of_mem
  intro a b ha hb before ay bx
  have aeq := inject a y ((NativeMemoryJobs.orderedRoster_members ..).mp ha) ym ay
  have beq := inject b x ((NativeMemoryJobs.orderedRoster_members ..).mp hb) xm bx
  subst a
  subst b
  exact lt.not_ge (before j oy ox vy vx)

theorem actual (δ ε : ℝ) (x y : Handle q D) (xm : x∈roster q p D) (ym : y∈roster q p D)
    (j : Fin (geometry q p).bodyCount) (ox : (G).owner.get x.site=some j) (oy : (G).owner.get y.site=some j)
    (modeX : direction x.role.role=some false) (modeY : direction y.role.role=some false)
    (root : (start q p D δ x).tree=(start q p D δ y).tree) (group : scope q p D δ ε x=scope q p D δ ε y)
    (vx : x.role.role.real=false) (vy : y.role.role.real=false) (lt : radius G x.site<radius G y.site) :
    test 0 (clock q p D δ ε (micro q) x) (clock q p D δ ε (micro q) y)=true := by
  let μ := micro q
  have valid := NativeMemoryJobs.root_valid q p D δ x ((NativeMemoryJobs.roster_exact q p D x).mp xm).2
  have widths := (NativeMemoryJobs.family q p D δ ε μ (NativeMemoryRegistration.micro_positive q)).widths ⟨_,valid⟩
  unfold clock NativeMemoryJobs.request NativeLaneForest.request
  apply pair μ D.count _ _ _ _ _ _ _
    (NativeMemoryRear.target q p D δ ε x xm j (by simpa only [NativeRoles.table_read] using ox) modeX)
    (NativeMemoryRear.target q p D δ ε y ym j (by simpa only [NativeRoles.table_read] using oy) modeY) root group
    (by simp [NativePassiveForest.virtual_code,vx]) (by simp [NativePassiveForest.virtual_code,vy])
    _ _ (requests q p D δ ε μ x y xm ym j ox oy vx vy lt) valid widths
  · exact List.mem_map_of_mem ((NativeMemoryJobs.orderedRoster_members ..).mpr xm)
  · exact List.mem_map_of_mem ((NativeMemoryJobs.orderedRoster_members ..).mpr ym)

end UndirectedSSSP.NativeMemoryRadiusOrder
