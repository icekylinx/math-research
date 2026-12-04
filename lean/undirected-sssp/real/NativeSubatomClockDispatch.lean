import NativeDiscoveryDirectory
import NativeSubatomClockPhysical
import NativeSubatomPlanningLegs
import NativePricedDiscovery
import NativeCertificateMetricCache

/-! Materialize the normalized atom's physical-source rows and root
starts once. Each parent reads only its own child rows. The numeric
search records the actual entering site of every newly discovered
child and its cumulative physical travel time. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomClockDispatch
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeGroupProjection (address)
open NativeRosterDirectory (Parent)
open NativePricedDiscovery (Arc)
open NativeGroupKeys (Member)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat) (pos : 0<C)
set_option quotPrecheck false
set_option maxHeartbeats 1800000
local notation "E" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "H" => NativeSubatomClockRouting.price es conn s j C pos
local notation "at_" => NativeSubatomSparseInput.place es conn s j
local notation "plan" => NativeSubatomSparseInput.planning es conn s j
local notation "edges" => NativeSubatomProgram.rows es conn s j
local notation "k" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "st" => NativeIntegerRouting.state E
local notation "T" => NativeBufferedForest.Ready E at_ H plan
local notation "fee" => NativeSubatomScaleSource.fee es conn s j
local notation "sz" => (NativeCatalogBoundaries.catalog E).slots+1

abbrev weight (i : Fin (edges).length) := NativeWideBlocks.price es ((edges).get i)

abbrev Cache := NativeDiscoveryDirectory.Cache E at_ H plan (weight es conn s j) (fun e => fee e.id)

def prepare : Cache es conn s j C pos := by
  let ready := NativeSubatomClockPhysical.ready es conn s j C pos
  let tips := NativeRootTips.table (NativeCatalogBoundaries.trees E) sz
  let inputs := (edges).toArray.toVector
  let prices := Vector.ofFn fun i : Fin (edges).length => NativeWideBlocks.price es (inputs.get i)
  let planData := plan
  let hosts := Vector.ofFn at_
  let rows := Vector.ofFn fun i : Fin (edges).length =>
    let r := planData.get i
    (hosts.get r.tail,hosts.get r.head,prices.get i)
  let amounts := Vector.ofFn fee
  refine ⟨ready,NativeBufferedForest.tipAt E ready.idx tips,rows.get,
    NativeCertificateMetricCache.query st (NativeIntegerRouting.good E) (fun e => amounts.get e.id),
    NativeBufferedForest.tip_eq E ready.idx tips rfl,?_,?_⟩
  · intro i
    have readRows : rows.get i=(hosts.get (planData.get i).tail,hosts.get (planData.get i).head,prices.get i) := Vector.getElem_ofFn i.isLt
    have readHost (x : Fin (4*n)) : hosts.get x=at_ x := Vector.getElem_ofFn x.isLt
    have readPrice : prices.get i=NativeWideBlocks.price es (inputs.get i) := Vector.getElem_ofFn i.isLt
    rw [readRows,readHost,readHost,readPrice]
    rfl
  · congr 1
    funext e
    exact Vector.getElem_ofFn e.id.isLt

end UndirectedSSSP.NativeSubatomClockDispatch
