import NativePreparedBatchRouting
import NativeAssignedMountedPopulation
import NativeMountedOfferVolume

/-! Numerical pair-join work for the installed original-graph mounted stock
and the registered/promoted trees actually offered to the physical compiler. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedMountedOfferWork
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (capacity)
open OrderedCuts (rank)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε) (η : ℝ)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "cfg" => NativeAssignedMountedService.configuration fees f eps η
local notation "stock" => NativeMountedMixedOffers.inventory fees f eps
local notation "base" => NativeMemoryPhysicalRoutes.quotes q P D
local notation "L" => NativeAssignedMountedService.layout fees f eps η

def routes : NativeAssignedMountedService.Routing fees f eps η :=
  NativePreparedBatchRouting.family q P D (cfg) (base) (stock)

theorem reference : routes fees f eps η=NativePreparedQuotedMixedProbes.family q P D (cfg) (base) (stock) :=
  NativePreparedBatchRouting.same q P D (cfg) (base) (stock)

theorem join_work : NativePreparedBatchRouting.measured q P D (cfg) (stock)≤32079104*N := by
  have rows := NativeAssignedMountedPopulation.family fees f eps η
  have cap := Nat.mul_le_mul_left (8*N) (NativeMountedMemorySlotBounds.doubled fees f eps)
  have count := NativeMountedOfferVolume.handles f eps fees
  apply (NativePreparedBatchRouting.work q P D (cfg) (stock)).trans
  omega

theorem present (j) (listed : j∈(L).jobs) (e : ℝ×(NativeMemoryJobs.Handle q D)×(NativeMemoryJobs.Handle q D))
    (boundary : e∈NativeAdjacentBoundaries.edges j.original.tree j.original.location.handle) :
    ((routes fees f eps η j listed) e.2.1 e.2.2).amount=
      (NativeRetimeMixedService.adjacent (base) (NativeRetimeMixedService.buckets (stock)) e.2.1 e.2.2).amount := by
  rw [reference]
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
  obtain ⟨stops,have_,rfl⟩ := (NativeFiberJobs.shape ..).mp hit
  exact NativeAssignedMixedRouting.purchased (cfg).family (NativeRoles.table (NativeGroupedSolve.geometry q P))
    (L).source (base) (stock) i e boundary

theorem discounted (j) (listed : j∈(L).jobs) (r : NativeClippedBoundaryTape.Row
    (NativeSelectedPaths.graph q.numerical) (NativeOrdinaryGraftedMetric.points q))
    (issued : r∈NativeMountedExteriorInstall.choices f eps) (i k : Fin (2*capacity q D))
    (enabledA : NativeMemoryJobs.enabled q P D (NativeMountedMixedOffers.atSlot fees f eps r.src i)=true)
    (enabledB : NativeMemoryJobs.enabled q P D (NativeMountedMixedOffers.atSlot fees f eps r.dst k)=true)
    (w : ℝ) (seam : (w,NativeMountedMixedOffers.atSlot fees f eps r.src i,
      NativeMountedMixedOffers.atSlot fees f eps r.dst k)∈NativeAdjacentBoundaries.edges j.original.tree j.original.location.handle) :
    ((routes fees f eps η j listed) (NativeMountedMixedOffers.atSlot fees f eps r.src i)
      (NativeMountedMixedOffers.atSlot fees f eps r.dst k)).amount≤r.road.amount :=
  (present fees f eps η j listed _ seam).le.trans
    (NativeMountedMixedOffers.purchased fees f eps r issued i k enabledA enabledB)

end UndirectedSSSP.NativeAssignedMountedOfferWork
