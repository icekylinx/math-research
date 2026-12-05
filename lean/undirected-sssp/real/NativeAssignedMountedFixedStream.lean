import NativeAssignedMountedBinTable
import NativeAssignedFixedOrdinal

/-! The retained original-anchor subsequence of the real expanded page visits
ordinary source bins monotonically. Only the two fixed placements are used
to establish order. The certificate roster order can differ. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeAssignedMountedFixedStream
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

open NativeAssignedAnchorShortcuts (dated)
open NativeReserveMetricBounds (names)
open NativeAssignedFixedOrdinal (Earlier)
local notation "atNative" => NativeAssignedFirstFixedRoots.native q P D ε 0 good ε.coe_nonneg guard η micro
local notation "bin" => NativeAssignedMountedCopyEndpoints.ordinary fees f eps
local notation "SiteAt" => fun i : Fin f.roots.size => Site ((Y).trees i.val)

def fixed (i : Fin f.roots.size) (v : SiteAt i×H) : Bool :=
  decide (OrderedCuts.original (atNative v.2)=(i.val,rank v.1))

def word (i : Fin f.roots.size) := names ((Y).trees i.val) (dated (page i))
def anchors (i : Fin f.roots.size) := (word fees f eps η i).filter (fixed fees f eps η i)

theorem in_order (i : Fin f.roots.size) (x y : SiteAt i) (a b : H)
    (first : page i x=some a) (last : page i y=some b)
    (one : OrderedCuts.original (atNative a)=(i.val,rank x)) (two : OrderedCuts.original (atNative b)=(i.val,rank y))
    (early : rank x<rank y) : rank (bin i a)≤rank (bin i b) := by
  obtain ⟨onA,homeA⟩ := NativeAssignedMountedBridgeSources.home fees f eps η i x a first
  obtain ⟨onB,homeB⟩ := NativeAssignedMountedBridgeSources.home fees f eps η i y b last
  have ordered : rank (slot i a)≤rank (slot i b) := by
    by_contra! reverse
    have before : Earlier (OrderedCuts.original (atOld b)) (OrderedCuts.original (atOld a)) := by
      rw [NativeAssignedMountedSeamUnits.homeSlot fees f eps i b homeB,NativeAssignedMountedSeamUnits.homeSlot fees f eps i a homeA]
      exact ⟨rfl,reverse⟩
    have after := NativeAssignedFixedOrdinal.native q P D ε 0 good ε.coe_nonneg guard η micro b a before
    change Earlier (OrderedCuts.original (atNative b)) (OrderedCuts.original (atNative a)) at after
    rw [one,two] at after
    exact (not_lt_of_ge early.le) after.2
  by_contra! reverse
  let t := tape (rt i)
  obtain ⟨j,ja⟩ := NativeAssignedMountedBinTable.placed fees f eps i a onA homeA
  obtain ⟨k,kb⟩ := NativeAssignedMountedBinTable.placed fees f eps i b onB homeB
  let fill := NativeFiberRefinement.localTree (fun z => (NativeMountedCopyFibers.cell fees t z).marks)
    (fun z => (NativeMountedCopyFibers.cell fees t z).price)
  have before : rank (NativeMountedCopyFibers.place fees t (bin i b) k)<rank (NativeMountedCopyFibers.place fees t (bin i a) j) :=
    NativeAssignedFixedOrdinal.injected _ fill (bin i b) (bin i a) _ _ reverse
  rw [ja,kb,NativeAssignedMountedBinTable.back_rank,NativeAssignedMountedBinTable.back_rank] at before
  exact (not_lt_of_ge ordered) before

private theorem named (i : Fin f.roots.size) (v : SiteAt i×H) (mem : v∈word fees f eps η i) : page i v.1=some v.2 := by
  unfold word at mem
  rw [NativeAssignedAnchorShortcuts.word] at mem
  obtain ⟨x,_,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨a,read,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  exact read

theorem ordered (i : Fin f.roots.size) :
    (anchors fees f eps η i).Pairwise (fun a b => rank (bin i a.2)≤rank (bin i b.2)) := by
  let xs := anchors fees f eps η i
  have before : xs.Pairwise (fun a b => rank a.1<rank b.1) :=
    (NativeAssignedAnchorShortcuts.ordered ((Y).trees i.val) (page i)).filter _
  apply List.pairwise_iff_getElem.mpr
  intro a b ha hb lt
  have left := List.mem_filter.mp (show xs[a]∈anchors fees f eps η i from List.getElem_mem ha)
  have right := List.mem_filter.mp (show xs[b]∈anchors fees f eps η i from List.getElem_mem hb)
  exact in_order fees f eps η i (xs[a]).1 (xs[b]).1 (xs[a]).2 (xs[b]).2
    (named fees f eps η i _ left.1) (named fees f eps η i _ right.1)
    (of_decide_eq_true left.2) (of_decide_eq_true right.2) (List.pairwise_iff_getElem.mp before a b ha hb lt)

end UndirectedSSSP.NativeAssignedMountedFixedStream
