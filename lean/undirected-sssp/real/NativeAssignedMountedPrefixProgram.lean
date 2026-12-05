import NativeAssignedMountedBinQuotes
import NativeAssignedMountedAnchorOffers
import NativePreparedQuotedProbeJournal
import NativeAssignedMountedOfferWork
import NativeAssignedAnchorRows
import NativeAssignedMixedAnchorSheet

/-! The production mounted auction with an indexed ordinary-bin prefix bid.
The expanded auction is built once. Its sparse certificates enter the final
registered purchase batch. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeAssignedMountedPrefixProgram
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

def mount := NativeAssignedGlobalSheets.mount (L).source ((cells).map (·.rows)) (batch) []

def quote (i : Fin (D).count) := reader ((mount fees f eps η).sheets.get i) (slots) (base)

theorem read (i : Fin (D).count) :
    quote fees f eps η i=reader
      (NativeRetimeMixedService.sheet (L).source (NativeColdLeaves.listed ((Y).trees i.val) (expanded i)) (model)) (slots) (base) := by
  have sheet := NativeAssignedGlobalSheets.mounted (L).source ((cells).map (·.rows)) (batch) [] (model)
    (fun ps k => NativePreparedOfferBatch.agrees (base) (stock) ps k) i
  rw [show ((cells).map (·.rows)).get i=((cells).get i).rows from Vector.getElem_map ..,
    NativeAssignedAnchorRows.actual] at sheet
  unfold quote
  rw [show (mount fees f eps η).sheets.get i=_ from sheet]

local notation "sparse" => NativeAssignedMountedAnchorOffers.sparse fees f eps η

def extra : List (Offer G pts) := sparse (mount fees f eps η) (base)

def offers : List (Offer G pts) :=
  let fallback := base
  let auction := stock
  let pages := (cells).map (·.rows)
  let staged := NativeAssignedGlobalSheets.mount (L).source pages (NativePreparedOfferBatch.roads fallback auction) []
  auction ++ sparse staged fallback
local notation "kept" => offers fees f eps η
local notation "paid" => fun a b : H => (adjacent (base) (buckets (kept)) a b).amount

def routes : NativeAssignedMountedService.Routing fees f eps η :=
  let fallback := base
  let auction := stock
  let pages := (cells).map (·.rows)
  let staged := NativeAssignedGlobalSheets.mount (L).source pages (NativePreparedOfferBatch.roads fallback auction) []
  let augmented := auction ++ sparse staged fallback
  NativePreparedBatchRouting.family q P D (cfg) fallback augmented

theorem routed : routes fees f eps η=NativePreparedQuotedMixedProbes.family q P D (cfg) (base) (kept) :=
  NativePreparedBatchRouting.same q P D (cfg) (base) (kept)

theorem offer (i : Fin (D).count) (a b : H)
    (present : let xs := ((registered).get i).filterMap id; (a,b)∈xs.zip xs.tail) :
    (⟨a,b,quote fees f eps η i a b⟩ : Offer G pts)∈kept :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
    List.mem_map_of_mem (f:=fun pair : H×H => (⟨pair.1,pair.2,quote fees f eps η i pair.1 pair.2⟩ : Offer G pts)) present⟩)

theorem weighted (i : Fin (D).count) :
    cost paid ((Y).trees i.val) (active i)≤cost (fun a b => ((model) a b).amount) ((Y).trees i.val) (expanded i) := by
  let t := (Y).trees i.val
  calc
    _≤cost (fun a b => (quote fees f eps η i a b).amount) t (active i) := by
      apply List.sum_le_sum
      intro e seen
      have present : e.2∈(((registered).get i).filterMap id).zip (((registered).get i).filterMap id).tail := by
        rw [NativeRetimeItineraryIndex.atRoot]
        change e.2∈(NativeReserveMetricBounds.names t (active i)).zip (NativeReserveMetricBounds.names t (active i)).tail
        rw [←NativeAdjacentBoundaries.partition]
        exact List.mem_map_of_mem (f:=Prod.snd) seen
      exact div_le_div_of_nonneg_right (NativeRetimeMixedService.purchased (base) (kept) _
        (offer fees f eps η i e.2.1 e.2.2 present)) bot_le
    _≤_ := by
      rw [read]
      apply NativeAssignedMixedAnchorSheet.weighted t (expanded i) (L).source (model) (base) (slots)
        (NativeBodyExtremes.ordered ((cfg).hierarchy i) ((Y).widths i)) ((Y).widths i)
      · intro a
        simp only [NativeRetimeMixedService.adjacent,dite_true] <;> rfl
      · exact NativeAssignedInertAnchors.callback q P D ε 0 good ε.coe_nonneg guard η micro mp i
      · exact NativeRetimeItineraryIndex.lookup Y T i

private theorem toCost {A : Type} (price : A→A→ℝ≥0) (t : NativeCappedForest.ClockTree) (label : MarkTree.Site t→Option A) :
    NativeAdjacentAllowance.bill price t label≤(cost price t label:ℝ) := by
  simp only [NativeAdjacentAllowance.bill,cost,NNReal.coe_list_sum,List.map_map,Function.comp_def,NNReal.coe_div]
  apply List.sum_le_sum
  intro e _
  by_cases hp : 0≤e.1
  · rw [Real.coe_toNNReal _ hp]
  · have hn := le_of_not_ge hp
    rw [Real.toNNReal_of_nonpos hn,NNReal.coe_zero,div_zero]
    exact div_nonpos_of_nonneg_of_nonpos (by positivity) hn

theorem gap (j) (listed : j∈(L).jobs) :
    NativePreparedQuotedProbeJournal.gaps q P D (base) (kept) j≤
      (cost (fun a b => ((model) a b).amount) ((Y).trees j.root.val) (expanded j.root):ℝ) := by
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
  obtain ⟨used,kept_,rfl⟩ := (NativeFiberJobs.shape ..).mp hit
  exact (toCost paid ((Y).trees i.val) (active i)).trans (NNReal.coe_le_coe.mpr (weighted fees f eps η i))

theorem purchased (j) (listed : j∈(L).jobs) :
    NativeAdjacentAllowance.bill (fun a b => ((routes fees f eps η j listed) a b).amount) j.original.tree
      j.original.location.handle≤(cost (fun a b => ((model) a b).amount) ((Y).trees j.root.val) (expanded j.root):ℝ) := by
  rw [routed]
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
  obtain ⟨used,kept_,rfl⟩ := (NativeFiberJobs.shape ..).mp hit
  calc
    _=NativeAdjacentAllowance.bill paid ((Y).trees i.val) (active i) :=
      NativeAssignedMixedRouting.bill Y T (L).source (base) (kept) i
    _≤(cost paid ((Y).trees i.val) (active i):ℝ) := toCost _ _ _
    _≤_ := NNReal.coe_le_coe.mpr (weighted fees f eps η i)

end UndirectedSSSP.NativeAssignedMountedPrefixProgram
