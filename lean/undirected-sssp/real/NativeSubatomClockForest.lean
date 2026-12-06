import NativeDiscoveryHierarchy
import NativeSubatomDiscoveryBudget

/-! The ordinary algorithm materializes the numerical discovery
tables and the normalized ordered forest on the compact true-zero
components. The cost includes recording the marked representatives
and all unused or external directory slots. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomClockForest
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat) (pos : 0<C)
set_option quotPrecheck false
local notation "E" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "H" => NativeSubatomClockRouting.price es conn s j C pos
local notation "at_" => NativeSubatomSparseInput.place es conn s j
local notation "plan" => NativeSubatomSparseInput.planning es conn s j
local notation "weight" => NativeSubatomClockDispatch.weight es conn s j
local notation "fee" => fun e => NativeSubatomScaleSource.fee es conn s j e.id
local notation "cache" => NativeSubatomClockDispatch.prepare es conn s j C pos
local notation "full" => NativeSubatomClockPhysical.preorder es conn s j C pos
local notation "dag" => NativeSubatomClockLayers.acyclic es conn s j C pos
local notation "cat" => NativeCatalogBoundaries.catalog E
local notation "k" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1

def tables := NativeDiscoveryTables.table E at_ H plan weight fee cache
def forest := NativeDiscoveryHierarchy.forest E at_ H plan weight fee cache full dag
def operations := NativeDiscoveryTables.work E at_ H plan weight fee cache

theorem paid : operations es conn s j C pos≤48*m+184*n+3 := by
  let x := at_ (NativeWideBlocks.index (LocalCopies.native s .inward))
  have all := NativeDiscoveryTables.measured E at_ H plan weight fee cache full x
  have arcs : (cache).ready.data.arcs.length≤8*m+4*n := by
    rw [(cache).ready.data.actual]
    simpa only [NativeSparseGroupGraph.graph,List.length_map] using (NativeSparseGroupGraph.count E at_ H plan).trans (NativeSubatomProgram.row_count es conn s j)
  have bounds := NativeForestCatalog.linear (NativeCatalogBoundaries.trees E) (NativeIntegerRouting.ordered E)
    (NativeForestVolume.all_names (NativeIntegerRouting.state E) (NativeIntegerRouting.good E))
  have names : k≤4*n+n := by
    have inj : Function.Injective (NativeSubatomPositiveRoutes.rep es conn s j) := fun a b eq =>
      (NativeSubatomPositiveRoutes.owner es conn s j a).symm.trans ((congrArg (NativeSubatomZeroNames.cell es conn s j) eq).trans (NativeSubatomPositiveRoutes.owner es conn s j b))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  change (cat).slots≤2*k ∧ (cat).entries.length≤2*k ∧ _ at bounds
  change operations es conn s j C pos≤_ at all
  omega

end UndirectedSSSP.NativeSubatomClockForest
