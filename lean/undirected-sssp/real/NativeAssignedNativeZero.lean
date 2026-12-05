import NativeAssignedIndexedExteriorDebits

/-! The numerical road at a physical mixed event is zero whenever both identifiers come from one native leaf. Membership and source equality are taken from the original retained forest, including parallel callback identifiers. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedNativeZero
open scoped NNReal BigOperators
open NativeGroupKeys (Member)
open NativeAssignedOuterStock (arity fee debit)
open NativeAdjacentBoundaries (edges)
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open NativeRetimeMixedService (adjacent buckets)
open NativeAssignedAnchorShortcuts (cost)
open NativeAdjacentAllowance (bill)
open OrderedCuts (rank)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
  (δ : ℝ≥0) (η : ℝ)
local notation "D" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "seed" => (0 : Fin (capacity q D))
local notation "Y" => NativeAssignedPromotedJobs.family q P D δ seed good δ.coe_nonneg large η micro np
local notation "page" => NativeAssignedInertAnchors.expanded q P D δ seed good δ.coe_nonneg large η micro np
local notation "dist" => fun a b => (NativeAssignedBatchRoads.reference out eps C cp a b).amount
local notation "routed" => NativeAssignedPhysicalOffers.routed out eps C cp δ η
local notation "roots" => NativeRetimeItineraryIndex.roots Y T
local notation "address" => fun a : Handle q D => (NativeRetimeItineraryIndex.book roots).get a.index
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "store" => NativeAssignedPhysicalOffers.inventory out eps C cp δ η
local notation "paid" => fun a b => (adjacent base (buckets store) a b).amount
local notation "source" => (NativeAssignedCalibratedJobs.program out eps C cp δ η).source
local notation "pool" => List.finRange f.roots.size
local notation "rows" => NativeShadowMerge.records q limit
local notation "catalog" => NativeCatalogBoundaries.catalog rows
local notation "idx" => NativeRosterDirectory.build rows
local notation "receipt" => NativePhysicalOuterOffers.Receipt q limit idx
local notation "cell" => NativeAssignedWeightedSlots.Slot (arity q limit)
local notation "H" => Handle q D
local notation "event" => ℝ×H×H
local notation "rd" => NativeAssignedOuterPurchases.read out eps C cp
local notation "capacityAt" => NativeAssignedExteriorStockLinear.rate (q:=q) (limit:=limit) ε


local notation "old" => out.forest eps
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "copy" => NativePreplacementRoster.copy q old clocks fit (D).shapes (D).positive
local notation "pts" => NativeCappedMemory.anchors q P D
local notation "whereOld" => NativeMemoryCertificateOrigins.location out eps
local notation "allRows" => NativeAssignedIndexedExteriorDebits.events out eps C cp δ η
local notation "origin" => NativeMemoryCertificateOrigins.origin out eps

def sourceKey (a : H) := OrderedCuts.original
  (NativeMarkedFiberJobs.location (D).count (D).names (D).fallback (NativeMemoryCopies.drop a))

theorem source_key (a : H) : sourceKey out eps C cp a=OrderedCuts.original (whereOld (copy a)) := by
  have h:=NativeForestRetime.located fit (old).names (old).count (old).fallback (NativeMemoryCopies.drop a)
  exact (congrArg OrderedCuts.original h).trans (NativeForestRetime.numbered fit _)

private theorem restored (a : H) (member : a∈NativeMemoryJobs.roster q P D) :
    NativeMemoryJobs.enabled q P old (copy a)=true := by
  have present:=(NativeMemoryJobs.physicalRoster_perm q P D).mem_iff.mpr member
  have mapped:=List.mem_map_of_mem (f:=copy) present
  rw [NativePreplacementRoster.copies] at mapped
  exact ((NativeMemoryJobs.roster_exact q P old _).mp ((NativeMemoryJobs.physicalRoster_perm q P old).mem_iff.mp mapped)).2

theorem endpoints (e : event) (posted : e∈allRows) :
    e.2.1∈NativeMemoryJobs.roster q P D ∧ e.2.2∈NativeMemoryJobs.roster q P D := by
  obtain ⟨i,_,held⟩:=List.mem_flatMap.mp posted
  obtain ⟨x,y,first,last,_⟩:=NativeAssignedAnchorShortcuts.edge_sites ((Y).trees i.val) (page i) e held
  exact ⟨(List.mem_filter.mp (NativeAssignedInertAnchors.emitted q P D δ seed good δ.coe_nonneg large η micro np i x _ first)).1,
    (List.mem_filter.mp (NativeAssignedInertAnchors.emitted q P D δ seed good δ.coe_nonneg large η micro np i y _ last)).1⟩

theorem stationary (a b : H) (one : a∈NativeMemoryJobs.roster q P D) (two : b∈NativeMemoryJobs.roster q P D)
    (same : sourceKey out eps C cp a=sourceKey out eps C cp b) :
    (NativeAssignedBatchRoads.reference out eps C cp a b).amount=0 := by
  rw [source_key,source_key] at same
  have loc : whereOld (copy a)=whereOld (copy b) := NativeMarkedFiberJobs.key_inj _ same
  have origins : origin (copy a)=origin (copy b) := by
    unfold NativeMemoryCertificateOrigins.origin NativeMemoryCertificateOrigins.raw
    rw [loc]
  have l:=NativeMemoryCertificateOrigins.projection out eps (copy a) (restored out eps C cp a one)
  have r:=NativeMemoryCertificateOrigins.projection out eps (copy b) (restored out eps C cp b two)
  rw [origins] at l
  have atSite : (pts).site a=(pts).site b := l.1.symm.trans r.1
  have phase : (pts).offset a=(pts).offset b := l.2.symm.trans r.2
  have fee:=NativeAssignedPromotedSourceBills.stationary out eps C cp a b atSite phase
  have zero (v : Option ℝ≥0) : NativeAssignedBatchRoads.charge 0 v=0 := by cases v <;> simp [NativeAssignedBatchRoads.charge]
  rw [NativeAssignedBatchRoads.reference,NativeAssignedBatchRoads.numeric]
  change NativeAssignedBatchRoads.charge (NativeAssignedBatchRoads.charge _ _) _=0
  rw [fee,zero,zero]

def crosses (e : event) : Bool := decide (sourceKey out eps C cp e.2.1≠sourceKey out eps C cp e.2.2)
local notation "seam" => crosses out eps C cp

private theorem trim (xs : List event) (inside : xs⊆allRows) (keep : event→Bool) :
    ((xs.filter keep).map (fun e=>(dist e.2.1 e.2.2:ℝ)/e.1)).sum=
      ((xs.filter (fun e=>keep e && seam e)).map (fun e=>(dist e.2.1 e.2.2:ℝ)/e.1)).sum := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have here:=endpoints out eps C cp δ η e (inside List.mem_cons_self)
    have rest:=ih (fun z inside_=>inside (List.mem_cons_of_mem _ inside_))
    cases kept : keep e with
    | false => simpa [List.filter_cons,kept] using rest
    | true =>
      by_cases eq : sourceKey out eps C cp e.2.1=sourceKey out eps C cp e.2.2
      · have zero:=stationary out eps C cp _ _ here.1 here.2 eq
        simpa [List.filter_cons,kept,crosses,eq,zero] using rest
      · simpa [List.filter_cons,kept,crosses,eq] using
          congrArg (fun r=>(dist e.2.1 e.2.2:ℝ)/e.1+r) rest

theorem billing :
    (NativeAssignedIndexedAnchorRoads.total out eps C cp δ η:ℝ)=
      (((allRows).filter seam).map (fun e=>(dist e.2.1 e.2.2:ℝ)/e.1)).sum := by
  rw [NativeAssignedIndexedExteriorDebits.real_cost]
  simpa using trim out eps C cp δ η allRows (fun _ h=>h) (fun _=>true)

theorem missing :
    NativeAssignedIndexedExteriorDebits.missing out eps C cp δ η=
      (((allRows).filter (fun e=>(rd e.2.1 e.2.2).isNone && seam e)).map (fun e=>(dist e.2.1 e.2.2:ℝ)/e.1)).sum :=
  trim out eps C cp δ η allRows (fun _ h=>h) _

end UndirectedSSSP.NativeAssignedNativeZero
