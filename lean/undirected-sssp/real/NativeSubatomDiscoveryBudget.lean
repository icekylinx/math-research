import NativeSubatomClockDispatch
import NativeDiscoveryVolume

/-! The scans of all normalized parents share their retained-arc
tables. An occurrence belongs to a single source-child address.
Every root-seed table contains exactly the ordinals of that parent,
so the DFS fuel and quoted transitions sum to linear input volume. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomDiscoveryBudget
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeGroupProjection (address)
open NativeRosterDirectory (Parent)
open NativeSubatomClockDispatch (Cache)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat) (pos : 0<C)
set_option quotPrecheck false
set_option maxHeartbeats 2100000
local notation "E" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "H" => NativeSubatomClockRouting.price es conn s j C pos
local notation "at_" => NativeSubatomSparseInput.place es conn s j
local notation "plan" => NativeSubatomSparseInput.planning es conn s j
local notation "st" => NativeIntegerRouting.state E
local notation "pre" => (NativePhysicalPreorder.run st).sites
local notation "k" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "cat" => NativeCatalogBoundaries.catalog E
variable (cache : Cache es conn s j C pos)
local notation "idx" => cache.ready.idx
local notation "sz" => fun p => ((idx).data.get p).size
local notation "weight" => NativeSubatomClockDispatch.weight es conn s j
local notation "fee" => fun e => NativeSubatomScaleSource.fee es conn s j e.id
local notation "exec" => NativeDiscoveryDirectory.run E at_ H plan weight fee cache

theorem work (start : Parent E→Fin k) :
    (∑p,(exec p (start p)).ops)≤48*m+164*n+2 := by
  have all := NativeDiscoveryVolume.work E at_ H plan weight fee cache (NativeSubatomClockPhysical.preorder es conn s j C pos) start
  have arcs : cache.ready.data.arcs.length≤8*m+4*n := by
    rw [cache.ready.data.actual]
    simpa only [NativeSparseGroupGraph.graph,List.length_map] using (NativeSparseGroupGraph.count E at_ H plan).trans (NativeSubatomProgram.row_count es conn s j)
  have bounds := NativeForestCatalog.linear (NativeCatalogBoundaries.trees E) (NativeIntegerRouting.ordered E)
    (NativeForestVolume.all_names st (NativeIntegerRouting.good E))
  have names : k≤4*n+n := by
    have inj : Function.Injective (NativeSubatomPositiveRoutes.rep es conn s j) := fun a b eq =>
      (NativeSubatomPositiveRoutes.owner es conn s j a).symm.trans ((congrArg (NativeSubatomZeroNames.cell es conn s j) eq).trans (NativeSubatomPositiveRoutes.owner es conn s j b))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  change (cat).slots≤2*k ∧ (cat).entries.length≤2*k ∧ _ at bounds
  omega

end UndirectedSSSP.NativeSubatomDiscoveryBudget
