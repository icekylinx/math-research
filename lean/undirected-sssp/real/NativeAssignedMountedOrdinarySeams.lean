import NativeAssignedMountedCopyEndpoints
import NativeMountedCopyUniqueness

/-! Discard the local copy refinement from every strictly payable mounted seam.
An injection into distinct bins of an ordered graft preserves their fork unit
exactly. This converts the actual bill to the ordinary clipped layout. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeAssignedMountedOrdinarySeams
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryGraft (Fees)
open NativeGraftedClocks (Forest)
open NativeGraftInnerSources (old)
open NativeRetimeMixedService (adjacent buckets)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0}
variable (fees : Fees q ε) (f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)) (eps : 0<ε) (η : ℝ)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "H" => NativeMemoryJobs.Handle q D
local notation "good" => NativeAssignedMountedRows.mounted_root fees f eps
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok N
local notation "micro" => NativeMemoryRegistration.micro q
local notation "mp" => NativeMemoryRegistration.micro_positive q
local notation "Y" => (NativeAssignedMountedService.configuration fees f eps η).family
local notation "page" => NativeAssignedInertAnchors.expanded q P D ε 0 good ε.coe_nonneg guard η micro mp
local notation "key" => fun a : H => old q (NativeAssignedMountedOrigins.origin fees f eps a)

local notation "atOld" => NativeAssignedMountedOrigins.location fees f eps

open OrderedCuts (rank)
open MarkTree (Site)
open NativeWideDefining (Vertex role)
open NativeOrdinaryGraftedMetric (points)
local notation "rt" => fun i : Fin f.roots.size => f.roots[i]
local notation "tape" => NativeMountedExteriorInstall.install f eps
local notation "payment" => fun i : Fin f.roots.size => NativeMountedCopyCalendar.payment fees f eps (rt i) (f.member i)
local notation "current" => NativeCappedMemory.anchors q P D
local notation "live" => NativeMemoryJobs.enabled q P D
local notation "slot" => NativeAssignedMountedSeamUnits.slot fees f eps
local notation "back" => NativeAssignedMountedSeamUnits.beforeAt fees f eps
local notation "roots" => NativeMountedCopyMemory.atRoot (NativeMountedCopyMemory.pieces fees f eps)
local notation "edge" => NativeAdjacentBoundaries.edges
local notation "cross" => NativeAssignedMountedBridgeSources.crossing fees f eps η

open NativeVirtualRosters (lca)
open NativeCappedForest (ClockTree capSite graft inject)
open BarrierOrder (HeightOrdered)
local notation "bin" => NativeAssignedMountedCopyEndpoints.ordinary fees f eps
local notation "oldUnit" => NativeAssignedMountedSeamUnits.unit fees f eps

private theorem capped (h : ℝ) (pos : 0≤h) {t : ClockTree} (a b : Site t) :
    (lca (capSite h a) (capSite h b)).height=min h (lca a b).height := by
  induction t with
  | vertex => cases a;cases b;exact (min_eq_right pos).symm
  | join l w r il ir =>
    cases a <;> cases b
    · exact il _ _
    · rfl
    · rfl
    · exact ir _ _

theorem injected (t : ClockTree) (inside : Site t→ClockTree) (sorted : HeightOrdered t)
    (a b : Site t) (apart : a≠b) (u : Site (inside a)) (v : Site (inside b)) :
    (lca (inject inside a u) (inject inside b v)).height=(lca a b).height := by
  induction t with
  | vertex => cases a;cases b;exact False.elim (apart rfl)
  | join l w r il ir =>
    have pos : 0≤w := (BarrierOrder.nonnegative sorted).1
    cases a with
    | left x =>
      cases b with
      | left y =>
        let fill := fun z : Site l => inside (.left z)
        change (lca (capSite w (inject fill x u)) (capSite w (inject fill y v))).height=(lca x y).height
        rw [capped w pos,il fill sorted.2.2.1 x y (fun eq => apart (congrArg Site.left eq)) u v]
        exact min_eq_right (((lca x y).height_le sorted.2.2.1).trans sorted.1)
      | right => rfl
    | right x =>
      cases b with
      | left => rfl
      | right y =>
        let fill := fun z : Site r => inside (.right z)
        change (lca (capSite w (inject fill x u)) (capSite w (inject fill y v))).height=(lca x y).height
        rw [capped w pos,ir fill sorted.2.2.2 x y (fun eq => apart (congrArg Site.right eq)) u v]
        exact min_eq_right (((lca x y).height_le sorted.2.2.2).trans sorted.2.1)

def unit (i : Fin f.roots.size) (a b : H) : ℝ := (lca (bin i a) (bin i b)).height

theorem actual (i : Fin f.roots.size) (e) (hit : e∈cross i) :
    oldUnit i e.2.1 e.2.2=unit fees f eps i e.2.1 e.2.2 := by
  let r := rt i
  let t := tape r
  let shape := NativeBodyExtremes.ordered (NativeOrdinaryGraftedService.hierarchy r) (NativeOrdinaryGraftedService.positive r eps (f.member i))
  let base := NativeOrdinaryGraftedService.mounted r
  let fill := NativeFiberRefinement.localTree (fun z => (NativeMountedCopyFibers.cell fees t z).marks)
    (fun z => (NativeMountedCopyFibers.cell fees t z).price)
  let cell := NativeMountedCopyFibers.cell fees t
  let at_ := fun a : H => back i (slot i a)
  have placed (x : Site ((Y).trees i.val)) (a : H) (saved : page i x=some a) :
      ∃j : Fin (cell (bin i a)).ports.size,NativeMountedCopyFibers.place fees t (bin i a) j=at_ a := by
    obtain ⟨on,home⟩ := NativeAssignedMountedBridgeSources.home fees f eps η i x a saved
    obtain ⟨v,read,_⟩ := NativeAssignedMountedOrigins.found fees f eps a on
    have named := (NativeAssignedMountedCopyEndpoints.named fees f eps i a home).trans read
    obtain ⟨y,j,pos,_⟩ := NativeMountedCopyUniqueness.issued r fees t (at_ a) v named
    have eq : bin i a=y := (congrArg (NativeMountedCopyFibers.outer fees t) pos.symm).trans
      (NativeMountedCopyFibers.original fees t y j).1
    subst y
    exact ⟨j,pos⟩
  obtain ⟨x,y,one,two,_⟩ := NativeAssignedAnchorShortcuts.edge_sites _ _ e (List.mem_filter.mp hit).1
  obtain ⟨j,left⟩ := placed x e.2.1 one
  obtain ⟨k,right⟩ := placed y e.2.2 two
  change (lca (at_ e.2.1) (at_ e.2.2)).height=_
  rw [←left,←right]
  exact injected base fill shape _ _ (NativeAssignedMountedCopyEndpoints.distinct fees f eps η i e hit) _ _

local notation "fare" => NativeAssignedMountedBridgeSources.allowance fees f eps
local notation "oldStock" => NativeMountedMixedOffers.inventory fees f eps
local notation "purchased" => fun a b : H => (adjacent (NativePreparedSiteRoutes.base q P D) (buckets oldStock) a b).amount

def total (i : Fin f.roots.size) := ((cross i).map
  (fun e => 2*(fare e.2.1 e.2.2:ℝ)/unit fees f eps i e.2.1 e.2.2)).sum

theorem bill (i : Fin f.roots.size) :
    (NativeAssignedAnchorShortcuts.cost purchased ((Y).trees i.val) (page i):ℝ)≤total fees f eps η i := by
  apply (NativeAssignedMountedSeamUnits.scaled fees f eps η i).trans_eq
  apply congrArg List.sum
  apply List.map_congr_left
  intro e hit
  rw [actual fees f eps η i e hit]

end UndirectedSSSP.NativeAssignedMountedOrdinarySeams
