import NativeAssignedMountedPrefixProgram
import NativeAssignedMountedOrdinarySeams
import NativeAssignedMountedAnchorOffers
import NativePreparedQuotedProbeJournal
import NativeAssignedMountedOfferWork
import NativeAssignedAnchorRows
import NativeAssignedMixedAnchorSheet

/-! Price the actual expanded transitions by the cheaper of two original
certificates at their own ordinary fork. Equal-port and stationary transitions
remain free even when the two callback handles differ. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeAssignedMountedOrdinaryBids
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
  {limit : Nat} {ε : ℝ≥0}
variable (fees : Fees q ε) (f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)) (eps : 0<ε) (η : ℝ)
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
local notation "base" => NativeAssignedMountedBinQuotes.paths fees f eps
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


local notation "prior" => NativePreparedSiteRoutes.base q P D
local notation "oldPrice" => fun a b : H => (adjacent (prior) (buckets (stock)) a b).amount
local notation "cross" => NativeAssignedMountedBridgeSources.crossing fees f eps η
local notation "fare" => NativeAssignedMountedBridgeSources.allowance fees f eps
local notation "prefix" => NativeAssignedMountedBinQuotes.distance fees f eps
local notation "unit" => NativeAssignedMountedOrdinarySeams.unit fees f eps
local notation "edge" => NativeAdjacentBoundaries.edges
local notation "price" => fun a b : H => ((model) a b).amount

private theorem matched {A V I : Type*} [DecidableEq A] {g : OriginalOutput.Graph V ℝ≥0 I}
    {p : NativeClockGaps.Anchors A V} (x y : A) (z : NativeCertificateRouter.Quote g p x y)
    (bid : Offer g p) (l : bid.src=x) (r : bid.dst=y) :
    (NativeRetimeMixedService.compare x y z bid).amount=min z.amount bid.road.amount := by
  unfold NativeRetimeMixedService.compare
  simp only [dite_eq_left l,dite_eq_left r]
  split
  · rename_i less
    exact (min_eq_right less.le).symm
  · rename_i large
    exact (min_eq_left (le_of_not_gt large)).symm

private theorem compare {A V I : Type*} [DecidableEq A] {g : OriginalOutput.Graph V ℝ≥0 I}
    {p : NativeClockGaps.Anchors A V} (x y : A) (a b : NativeCertificateRouter.Quote g p x y)
    (bid : Offer g p) (less : a.amount≤b.amount) :
    (NativeRetimeMixedService.compare x y a bid).amount≤(NativeRetimeMixedService.compare x y b bid).amount := by
  by_cases l : bid.src=x
  · by_cases r : bid.dst=y
    · rw [matched x y a bid l r,matched x y b bid l r]
      exact min_le_min_right _ less
    · simpa only [NativeRetimeMixedService.compare,dite_eq_left l,dite_eq_right r] using less
  · simpa only [NativeRetimeMixedService.compare,dite_eq_right l] using less

theorem cheaper (x y : H) : price x y≤oldPrice x y := by
  have run (xs : List (Offer G pts)) (a b : NativeCertificateRouter.Quote G pts x y)
      (le : a.amount≤b.amount) : (xs.foldl (NativeRetimeMixedService.compare x y) a).amount≤
        (xs.foldl (NativeRetimeMixedService.compare x y) b).amount := by
    induction xs generalizing a b with
    | nil => exact le
    | cons v xs ih => exact ih _ _ (compare x y a b v le)
  by_cases eq : x=y
  · simp only [NativeRetimeMixedService.adjacent,dite_eq_left eq,le_refl]
  · unfold NativeRetimeMixedService.adjacent
    rw [dite_eq_right eq,dite_eq_right eq]
    exact run _ _ _ (NativeAssignedMountedBinQuotes.cheaper fees f eps x y)

theorem atRoot (i : Fin f.roots.size) (e) (seen : e∈edge ((Y).trees i.val) (expanded i)) :
    price e.2.1 e.2.2≤min (fare e.2.1 e.2.2) (prefix i e.2.1 e.2.2) :=
  le_min ((cheaper fees f eps _ _).trans (NativeAssignedMountedBridgeSources.enough fees f eps η i e seen))
    ((NativeRetimeMixedService.cheaper (base) (buckets (stock)) _ _).trans (NativeAssignedMountedBinQuotes.purchased fees f eps η i e seen))

def weighted (i : Fin f.roots.size) := ((cross i).map fun e =>
  2*((min (fare e.2.1 e.2.2) (prefix i e.2.1 e.2.2):ℝ≥0):ℝ)/unit i e.2.1 e.2.2).sum

theorem bill (i : Fin f.roots.size) :
    (cost price ((Y).trees i.val) (expanded i):ℝ)≤weighted fees f eps η i := by
  classical
  let xs := edge ((Y).trees i.val) (expanded i)
  let amount := fun e : ℝ×H×H => price e.2.1 e.2.2/e.1.toNNReal
  let debit := fun e : ℝ×H×H => 2*((min (fare e.2.1 e.2.2) (prefix i e.2.1 e.2.2):ℝ≥0):ℝ)/unit i e.2.1 e.2.2
  have costed (e : ℝ×H×H) (yes : e∈cross i) : (amount e:ℝ)≤debit e := by
    obtain ⟨seen,yes_⟩ := List.mem_filter.mp yes
    have across := (of_decide_eq_true yes_).1
    let fee := min (fare e.2.1 e.2.2) (prefix i e.2.1 e.2.2)
    obtain ⟨_,_,_,_,posC,scale⟩ := NativeAssignedMountedSeamUnits.actual fees f eps η i e seen across
    obtain ⟨x,y,readX,readY,scaled⟩ := NativeAssignedMountedSeamUnits.normalized fees f eps η i e seen across fee
    have tighter := div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr (atRoot fees f eps η i e seen)) (by linarith only [posC,scale] : 0≤e.1)
    change ((price e.2.1 e.2.2/e.1.toNNReal:ℝ≥0):ℝ)≤2*(fee:ℝ)/unit i e.2.1 e.2.2
    rw [NNReal.coe_div,Real.coe_toNNReal _ (by linarith only [posC,scale]),←NativeAssignedMountedOrdinarySeams.actual fees f eps η i e yes]
    unfold NativeAssignedMountedSeamUnits.unit
    rw [NativeAssignedMountedSeamUnits.readSlot fees f eps i _ x readX,NativeAssignedMountedSeamUnits.readSlot fees f eps i _ y readY]
    exact tighter.trans scaled
  let due := fun e : ℝ×H×H => NativeAssignedMountedBridgeSources.owes fees f eps e.2.1 e.2.2
  have walk (ys : List (ℝ×H×H)) (inside : ys⊆xs) :
      ((ys.map amount).sum:ℝ)≤((ys.filter (fun e => decide (due e))).map debit).sum := by
    induction ys with
    | nil => simp
    | cons e tail ih =>
      have later := ih (fun z hz => inside (List.mem_cons_of_mem _ hz))
      have seen := inside List.mem_cons_self
      by_cases hit : due e
      · have keep : e∈cross i := List.mem_filter.mpr ⟨seen,decide_eq_true hit⟩
        simpa only [List.filter_cons,decide_eq_true hit,if_true,List.map_cons,List.sum_cons,NNReal.coe_add] using add_le_add (costed e keep) later
      · have absent : e∉cross i := fun h => hit (of_decide_eq_true (List.mem_filter.mp h).2)
        have zero : price e.2.1 e.2.2=0 := le_antisymm ((cheaper fees f eps _ _).trans_eq
          (NativeAssignedMountedBridgeSources.waived fees f eps η i e seen absent)) bot_le
        simp only [List.filter_cons,decide_eq_false hit,Bool.false_eq_true,if_false,List.map_cons,List.sum_cons,NNReal.coe_add,
          show amount e=0 from by simp [amount,zero],NNReal.coe_zero,zero_add]
        exact later
  exact walk xs (fun _ h => h)

end UndirectedSSSP.NativeAssignedMountedOrdinaryBids
