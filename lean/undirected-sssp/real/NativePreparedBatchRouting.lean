import NativePreparedOfferBatch
import NativeAssignedGlobalSheets
import NativePreparedQuotedMixedProbes

/-! Assemble the configured physical itinerary sheets from all actual
requests in one pair join. The compiler receives this shared reader.
The reference destination-bucket scan is used only in the proof. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativePreparedBatchRouting
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeRetimeMixedService (Offer adjacent buckets reader)
open NativeRetimeItineraryIndex (roots book)
variable {n m : Nat} {src : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es src}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (cfg : NativePreparedQuotedLayout.Configuration q p D)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "pts" => NativeCappedMemory.anchors q p D
local notation "X" => cfg.family
local notation "start" => (L).source
local notation "word" => roots X T
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
variable (base : ∀a b : Handle q D,NativeCertificateRouter.Quote
    (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D) a b)
  (offers : List (Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D)))
local notation "batch" => NativePreparedOfferBatch.roads base offers
local notation "model" => adjacent base (buckets offers)
local notation "built" => NativeAssignedGlobalSheets.mount start word (batch) []

def family : NativePreparedQuotedRouting.Family q p D cfg :=
  let pages := word
  let stored := NativeAssignedGlobalSheets.mount start pages (batch) []
  let indices := book pages
  let ordinal := fun a : H => indices.get a.index
  fun j _ => reader (stored.sheets.get j.root) ordinal base

theorem same : family q p D cfg base offers=NativePreparedQuotedMixedProbes.family q p D cfg base offers := by
  funext j listed
  let read := fun a : H => (book word).get a.index
  let chosen := NativeRetimeMixedService.sheet start ((word).get j.root) (model)
  have one : (built).sheets.get j.root=chosen :=
    NativeAssignedGlobalSheets.mounted start word (batch) [] (model) (fun ps i => NativePreparedOfferBatch.agrees base offers ps i) j.root
  have old : (NativeAssignedMixedRouting.build X T start base offers).sheets.get j.root=chosen :=
    Vector.getElem_map ..
  change reader ((built).sheets.get j.root) read base=reader
    ((NativeAssignedMixedRouting.build X T start base offers).sheets.get j.root) read base
  rw [one,old]

def measured :=
  let pages := word
  let asks := NativeAssignedGlobalSheets.full start pages []
  NativeAssignedPairMinimum.work (NativePreparedOfferBatch.key (pts:=pts)) NativePreparedOfferBatch.price
    (NativePreparedOfferBatch.asks asks) offers

theorem requests :
    (NativeAssignedGlobalSheets.lines start word).flatten.length=((List.finRange D.count).map (fun i => OrderedCuts.rank.lpack (X.trees i.val))).sum := by
  rw [NativeAssignedGlobalSheets.population]
  have vec : (word).toList=(List.finRange D.count).map (fun i => (word).get i) := by
    apply List.ext_getElem
    · simp
    · intro i ha hb
      simp
  rw [vec,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change ((word).get i).length=_
  rw [NativeRetimeItineraryIndex.atRoot,NativeColdLeaves.size]

theorem work :
    measured q p D cfg offers≤2*(8*q.addresses.size*(2*capacity q D))+
      10*((List.finRange D.count).map (fun i => OrderedCuts.rank.lpack (X.trees i.val))).sum+9*offers.length := by
  let asks := NativeAssignedGlobalSheets.full start word []
  have bound := NativePreparedOfferBatch.work (stock:=offers) asks
  have size := requests q p D cfg
  apply bound.trans
  change 2*(8*q.addresses.size*(2*capacity q D))+(0+(NativeAssignedGlobalSheets.lines start word).flatten.length)+
    9*(offers.length+(0+(NativeAssignedGlobalSheets.lines start word).flatten.length))≤_
  rw [Nat.zero_add,size]
  omega

end UndirectedSSSP.NativePreparedBatchRouting
