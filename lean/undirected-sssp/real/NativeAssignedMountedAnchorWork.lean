import NativeAssignedMountedAnchorOffers

/-! Pay the two global joins, one for the expanded anchor tape and one
for the final callback tape. Count all duplicate requests, extra prefix
bids and both complete handle-key ranges. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeAssignedMountedAnchorWork
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (capacity Handle)
open NativeRetimeMixedService (reader Offer adjacent buckets)
open NativeAssignedAnchorShortcuts (cost)
open OrderedCuts (rank)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε) (η : ℝ)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "cfg" => NativeAssignedMountedService.configuration fees f eps η
local notation "Y" => (cfg).family
local notation "L" => NativeAssignedMountedService.layout fees f eps η
local notation "H" => Handle q D
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "pts" => NativeCappedMemory.anchors q P D
local notation "stock" => NativeMountedMixedOffers.inventory fees f eps
local notation "base" => NativePreparedSiteRoutes.base q P D
local notation "good" => NativeAssignedMountedRows.mounted_root fees f eps
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok N
local notation "micro" => NativeMemoryRegistration.micro q
local notation "mp" => NativeMemoryRegistration.micro_positive q
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "registered" => NativeRetimeItineraryIndex.roots Y T
local notation "active" => NativeFiberJobs.handle Y T
local notation "cells" => NativeAssignedAnchorRows.pages q P D ε 0 good ε.coe_nonneg guard η micro mp
local notation "expanded" => NativeAssignedInertAnchors.expanded q P D ε 0 good ε.coe_nonneg guard η micro mp
local notation "batch" => NativePreparedOfferBatch.roads (base) (stock)
local notation "model" => adjacent (base) (buckets (stock))
local notation "slots" => fun a : H => (NativeRetimeItineraryIndex.book (registered)).get a.index


local notation "available" => NativeAssignedMountedAnchorOffers.offers fees f eps η
local notation "more" => NativeAssignedMountedAnchorOffers.extra fees f eps η
local notation "paths" => NativeAssignedMountedAnchorOffers.routes fees f eps η
local notation "physicalSize" => ((List.finRange (D).count).map (fun i => rank.lpack ((Y).trees i.val))).sum

private theorem numbered {A : Type*} {d : Nat} (v : Vector A d) (cost : A→Nat) :
    v.toList.map cost=(List.finRange d).map (fun i => cost (v.get i)) := by
  apply List.ext_getElem <;> simp [Vector.get]

theorem expanded_size :
    (NativeAssignedGlobalSheets.lines (L).source ((cells).map (·.rows))).flatten.length=physicalSize := by
  rw [NativeAssignedGlobalSheets.population,numbered]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [show ((cells).map (·.rows)).get i=((cells).get i).rows from Vector.getElem_map ..,
    NativeAssignedAnchorRows.actual,NativeColdLeaves.size]

theorem extra_count : (more).length≤physicalSize := by
  let raw := registered
  let piece := fun i : Fin (D).count =>
    let named := (raw.get i).filterMap id
    (named.zip named.tail).length
  have each (i : Fin (D).count) : piece i≤rank.lpack ((Y).trees i.val) := by
    have size : (raw.get i).length=rank.lpack ((Y).trees i.val) := by
      change ((NativeRetimeItineraryIndex.roots Y T).get i).length=_
      rw [NativeRetimeItineraryIndex.atRoot,NativeColdLeaves.size]
    change (((raw.get i).filterMap id).zip ((raw.get i).filterMap id).tail).length≤_
    rw [List.length_zip]
    exact (min_le_left ..).trans ((List.length_filterMap_le ..).trans_eq size)
  have count : (more).length=((List.finRange (D).count).map piece).sum := by
    simp only [NativeAssignedMountedAnchorOffers.extra,NativeAssignedMountedAnchorOffers.sparse,List.length_flatMap,
      List.map_map,Function.comp_def,List.length_map,piece,raw]
  rw [count]
  exact List.sum_le_sum (fun i _ => each i)

theorem offer_count : (available).length≤3527296*N := by
  have inventory : (available).length=(stock).length+(more).length := List.length_append ..
  have initial := NativeMountedOfferVolume.handles f eps fees
  have extra := extra_count fees f eps η
  have sizes := NativeAssignedMountedPopulation.family fees f eps η
  omega

def work :=
  let xs := NativeAssignedGlobalSheets.full (L).source ((cells).map (·.rows)) []
  NativeAssignedPairMinimum.work (NativePreparedOfferBatch.key (pts:=pts)) NativePreparedOfferBatch.price
    (NativePreparedOfferBatch.asks xs) (stock) +
      NativePreparedBatchRouting.measured q P D (cfg) (available)

theorem purchases : work fees f eps η≤67149952*N := by
  let pages := (cells).map (·.rows)
  let asks := NativeAssignedGlobalSheets.full (L).source pages []
  have quantity := expanded_size fees f eps η
  have source := NativeMountedOfferVolume.handles f eps fees
  have sizes := NativeAssignedMountedPopulation.family fees f eps η
  have additional := extra_count fees f eps η
  have cells_ := Nat.mul_le_mul_left (8*N) (NativeMountedMemorySlotBounds.doubled fees f eps)
  have first := NativePreparedOfferBatch.work (stock:=(stock)) asks
  have last := NativePreparedBatchRouting.work q P D (cfg) (available)
  have inventory : (available).length=(stock).length+(more).length := List.length_append ..
  change _≤2*(8*N*(2*capacity q D))+(0+(NativeAssignedGlobalSheets.lines (L).source pages).flatten.length)+
    9*((stock).length+(0+(NativeAssignedGlobalSheets.lines (L).source pages).flatten.length)) at first
  rw [Nat.zero_add,quantity] at first
  rw [inventory] at last
  apply (Nat.add_le_add first last).trans
  omega

/-- At most two endpoint row reads per quoted request. The third list is
the issued sparse prefix stock, whose reader has a physical fallback. -/
def siteReads :=
  2*((NativeAssignedGlobalSheets.lines (L).source ((cells).map (·.rows))).flatten.length+
    (NativeAssignedGlobalSheets.lines (L).source (registered)).flatten.length+(more).length)

theorem site_reads : siteReads fees f eps η≤1994496*N := by
  have one := expanded_size fees f eps η
  have two := NativePreparedBatchRouting.requests q P D (cfg)
  have three := extra_count fees f eps η
  have bound := NativeAssignedMountedPopulation.family fees f eps η
  change (NativeAssignedGlobalSheets.lines (L).source (registered)).flatten.length=physicalSize at two
  unfold siteReads
  omega

theorem joins_and_sites : work fees f eps η+siteReads fees f eps η+N≤69144449*N := by
  have joins := purchases fees f eps η
  have reads := site_reads fees f eps η
  omega

def bill (j : NativeCopiedForest.Job N (2*capacity q D) (D).count) : ℝ :=
  (cost (fun a b => ((model) a b).amount) ((Y).trees j.root.val) (expanded j.root):ℝ)

theorem probes (compare : DecidableLE ℝ) :
    let out := NativePreparedQuotedAgenda.run q P D (cfg) (paths) compare
    (((out.opened.map (NativePreparedQuotedProbeJournal.count q P D (cfg) (paths))).sum:Nat):ℝ)≤
      23269120*(N:ℝ)+48*((L).jobs.map (bill fees f eps η)).sum := by
  rw [NativeAssignedMountedAnchorOffers.routed]
  have real := NativePreparedQuotedProbeJournal.opened q P D (cfg) (base) (available) compare
  have sizes := NativeAssignedMountedPopulation.real fees f eps η
  have gap : ((L).jobs.map (NativePreparedQuotedProbeJournal.gaps q P D (base) (available))).sum≤
      ((L).jobs.map (bill fees f eps η)).sum :=
    List.sum_le_sum (fun j hj => NativeAssignedMountedAnchorOffers.gap fees f eps η j hj)
  apply real.trans
  linarith only [sizes,gap]

end UndirectedSSSP.NativeAssignedMountedAnchorWork
