import NativeAssignedIndexedCompletedBills

/-! Weighted completed mixed purchases on the actual indexed execution.
Each paid gap may use the physical expanded prefix sheet installed in
its own root. Numeric occurrence rows retain every original request. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeAssignedIndexedAnchorRoads
open scoped NNReal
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
local notation "label" => NativeFiberJobs.handle Y T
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
variable (i : Fin f.roots.size)
local notation "tree" => (Y).trees i.val

def anchored := cost dist tree (page i)

theorem sparse :
    cost paid tree (label i)≤anchored out eps C cp δ η i := by
  calc
    _≤cost (fun a b => (routed i a b).amount) tree (label i) := by
      apply List.sum_le_sum
      intro e seen
      have appears : e.2∈(((roots).get i).filterMap id).zip (((roots).get i).filterMap id).tail := by
        rw [NativeRetimeItineraryIndex.atRoot]
        change e.2∈(NativeReserveMetricBounds.names tree (label i)).zip (NativeReserveMetricBounds.names tree (label i)).tail
        rw [←NativeAdjacentBoundaries.partition]
        exact List.mem_map_of_mem (f:=Prod.snd) seen
      exact div_le_div_of_nonneg_right (NativeRetimeMixedService.purchased base store _
        (NativeAssignedPhysicalOffers.expanded_offer out eps C cp δ η i e.2.1 e.2.2 appears)) bot_le
    _≤_ := by
      rw [NativeAssignedPhysicalOffers.route_at]
      exact NativeAssignedMixedAnchorSheet.weighted tree (page i) source (NativeAssignedBatchRoads.reference out eps C cp)
        base address (NativeBodyExtremes.ordered (NativeAssignedMixedProgram.hierarchy out eps C cp δ η i) ((Y).widths i))
        ((Y).widths i) (NativeAssignedBatchRoads.stationary out eps C cp) (label i)
        (NativeAssignedInertAnchors.callback q P D δ seed good δ.coe_nonneg large η micro np i)
        (NativeRetimeItineraryIndex.lookup Y T i)

theorem purchased : bill paid tree (label i)≤(anchored out eps C cp δ η i:ℝ) := by
  have eq : bill paid tree (label i)=(cost paid tree (label i):ℝ) := by
    simp only [bill,cost,NNReal.coe_list_sum,List.map_map,Function.comp_def,NNReal.coe_div]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e hit
    rw [Real.coe_toNNReal _ (NativeAssignedOuterPurchases.width out eps C cp δ η i e hit).le]
  exact eq.le.trans (NNReal.coe_le_coe.mpr (sparse out eps C cp δ η i))

theorem program : NativeAssignedOuterForest.credit out eps C cp δ η i≤
    70*(rank.lpack tree:ℝ)+48*(anchored out eps C cp δ η i:ℝ) := by
  let Q := NativeAssignedMixedRouting.quotes Y T source base store
  let quoteAt := fun a b => (Q i a b).amount
  have affordable := NativeAdjacentAllowance.actual quoteAt tree ((Y).widths i)
    (NativeAssignedMixedProgram.hierarchy out eps C cp δ η i) (label i)
  change NativeAssignedMixedProgram.allowance out eps C cp δ η store i≤
    11*(rank.lpack tree:ℝ)+8*bill quoteAt tree (label i) at affordable
  rw [NativeAssignedMixedRouting.bill Y T source base store i] at affordable
  have funds := NativeAssignedMixedProgram.credit out eps C cp δ η store i
  have localBill := purchased out eps C cp δ η i
  change NativeCappedRecursiveCredit.budget (NativeAssignedMixedProgram.compile out eps C cp δ η store i).depth
    (NativeAssignedMixedProgram.compile out eps C cp δ η store i).program≤_
  linarith only [affordable,funds,localBill]

def total := ((pool).map (anchored out eps C cp δ η)).sum

theorem forest (compare : DecidableLE ℝ) : (NativeAssignedIndexedForest.failures out eps C cp δ η compare:ℝ)≤
    70*(((pool).map (fun j => rank.lpack ((Y).trees j.val))).sum:ℝ)+48*(total out eps C cp δ η:ℝ) := by
  have measure := NativeAssignedIndexedForest.paid out eps C cp δ η compare
  apply measure.trans
  have sum (xs : List (Fin f.roots.size)) : (xs.map (NativeAssignedOuterForest.credit out eps C cp δ η)).sum≤
      70*((xs.map (fun j => rank.lpack ((Y).trees j.val))).sum:ℝ)+48*((xs.map (anchored out eps C cp δ η)).sum:ℝ) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have one := program out eps C cp δ η a
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,NNReal.coe_add]
      linarith only [one,ih]
  exact sum pool

open NativeGraftPassivePrices (delta epsilon positive)
variable (es0 : InputEdges n m ℝ≥0) (s0 : Fin n) (limit0 : Nat)
local notation "quotient" => (ExecutableFrontend.sourceMask es0 s0).quotient
local notation "F" => NativeGraftedClocks.run quotient limit0 delta
local notation "built" => NativeMemoryGraft.compile F (NativeGraftedNames.build F) (NativeMemoryGraft.prices quotient delta)

theorem original (compare : DecidableLE ℝ) : (NativeAssignedIndexedForest.failures built positive C cp delta epsilon compare:ℝ)≤
    70*((95872*(quotient).addresses.size:Nat):ℝ)+48*(total built positive C cp delta epsilon:ℝ) := by
  apply (forest built positive C cp delta epsilon compare).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (NativeAssignedTreeVolume.actual quotient epsilon limit0 delta positive C cp delta)) (by norm_num : (0:ℝ)≤70)) le_rfl

end UndirectedSSSP.NativeAssignedIndexedAnchorRoads
