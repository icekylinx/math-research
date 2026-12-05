import NativeAssignedMountedBinTable
import NativeAssignedPrefixPurchase

/-! An indexed real route for arbitrary expanded transitions in one mounted
root. Each purchase competes with the current auction fallback and with
the installed ordinary sheet between its two recovered physical bins. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeAssignedMountedBinQuotes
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

open NativeCertificateRouter (Quote)
open NativeCopiedRows (Copy)
local notation "geometry" => NativeGroupedSolve.geometry q P
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "lower" => NativePreparedSiteRoutes.base q P D
local notation "coord" => NativePreparedSiteRoutes.coordinates
local notation "houses" => NativeAssignedMountedBinTable.build fees f eps
local notation "bin" => NativeAssignedMountedCopyEndpoints.ordinary fees f eps

def sheets : NativeAssignedPrefixPurchase.Index G (points q) f.roots.size :=
  let native := tape
  ⟨Vector.ofFn fun i : Fin f.roots.size => (native (rt i)).sheet⟩

def view {b : Nat} (rows : NativeRoles.Table q.addresses.size b) (v : Vertex q) :=
  coord rows (⟨role q v,0⟩ : Copy q.addresses.size 1)

def inspect : (a b : H)→Quote G current a b×Nat :=
  let owners := houses
  let installed := sheets f eps
  let rows := NativeRoles.table geometry
  NativeAssignedPrefixPurchase.runWithTime (coord rows) (fun _ => rfl) (view (q:=q) rows) (fun _ => rfl)
    (lower) installed owners.read

def paths : (a b : H)→Quote G current a b :=
  let quoted := inspect fees f eps
  fun a b => (quoted a b).1

theorem time_reads (a b : H) : (inspect fees f eps a b).2≤2 :=
  NativeAssignedPrefixPurchase.times .. 

theorem cheaper (a b : H) : (paths fees f eps a b).amount≤((lower) a b).amount :=
  NativeAssignedPrefixPurchase.bounded .. 

theorem at_site (a b : H) (eq : (current).site a=(current).site b) :
    ((paths fees f eps a b).amount:ℝ)=|(current).offset b-(current).offset a| := by
  exact le_antisymm ((NNReal.coe_le_coe.mpr (cheaper fees f eps a b)).trans_eq (NativePreparedSiteRoutes.at_site q P D a b eq))
    (NativePreparedSiteRoutes.displacement _)

def account (i : Fin f.roots.size) (a : H) := NativeMountedTapeCoordinates.coordinate f eps (rt i)
  ⟨rank (bin i a),OrderedCuts.rank_lt _⟩

def distance (i : Fin f.roots.size) (a b : H) := NativeAssignedPrefixPurchase.interval
  (tape (rt i)).sheet (account fees f eps i a) (account fees f eps i b)

theorem actual (i : Fin f.roots.size) (a b : H)
    (onA : live a=true) (homeA : (atOld a).tree=i.val)
    (onB : live b=true) (homeB : (atOld b).tree=i.val) :
    (paths fees f eps a b).amount≤distance fees f eps i a b := by
  let T := NativeRoles.table geometry
  let S := (tape (rt i)).sheet
  let K := sheets f eps
  have row : K.sheets.get i=S := Vector.getElem_ofFn _
  have left := NativeAssignedMountedBinTable.read fees f eps i a onA homeA
  have right := NativeAssignedMountedBinTable.read fees f eps i b onB homeB
  have idx (a : H) : NativeAssignedPrefixPurchase.position S (rank (bin i a))=account fees f eps i a := by
    apply Fin.ext
    change min (rank (bin i a)+1) S.length=rank (bin i a)+1
    have size : S.length=rank.lpack (NativeOrdinaryGraftedService.mounted (rt i)) := (tape (rt i)).extent
    rw [size]
    exact min_eq_left (OrderedCuts.rank_lt (bin i a))
  have fit (a : H) (on : live a=true) (home : (atOld a).tree=i.val) :
      coord T a=view (q:=q) T (S.labels.get (account fees f eps i a)) := by
    have ok := NativeAssignedMountedCopyEndpoints.aligned fees f eps i a on home
    exact Prod.ext ok.1 ok.2
  let source := view (q:=q) T
  let observer := fun a : H => coord T a
  have read := NativeAssignedPrefixPurchase.atRoot observer (fun _ => rfl) source (fun _ => rfl)
    (lower) K (houses).read a b i _ _ left right
  change (NativeAssignedPrefixPurchase.run observer (fun _ => rfl) source (fun _ => rfl) (lower) K (houses).read a b).amount≤_
  rw [read,row,idx,idx]
  exact NativeAssignedPrefixPurchase.bought observer (fun _ => rfl) source (fun _ => rfl) (lower) S _ _ a b
    (fit a onA homeA) (fit b onB homeB)

theorem purchased (i : Fin f.roots.size) (e) (hit : e∈edge ((Y).trees i.val) (page i)) :
    (paths fees f eps e.2.1 e.2.2).amount≤distance fees f eps i e.2.1 e.2.2 := by
  obtain ⟨x,y,one,two,_⟩ := NativeAssignedAnchorShortcuts.edge_sites _ _ e hit
  obtain ⟨a,b⟩ := NativeAssignedMountedBridgeSources.home fees f eps η i x _ one
  obtain ⟨c,d⟩ := NativeAssignedMountedBridgeSources.home fees f eps η i y _ two
  exact actual fees f eps i _ _ a b c d

end UndirectedSSSP.NativeAssignedMountedBinQuotes
