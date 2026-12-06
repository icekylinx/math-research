import NativeDiscoveryLeafOrder

/-! Each compact business handle appears exactly once in the actual
ordinary DFS forest, including handles with no outgoing business row. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeDiscoveryForestPartition
open scoped NNReal
open NativeGroupKeys (Member)
open NativeMergeHierarchy (Tree Link Acyclic)
open NativeDiscoveryDirectory (Cache)
variable {n v w b : Nat} {I D : Type*} [LinearOrder D]
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→D)
  (planning : Vector (ShadowCompiler.Row (Fin v) D) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (cache : Cache rs embed height planning price fee)
variable (full : (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites.Perm (List.finRange n))
  (dag : Acyclic (NativeCheapSiblingOrder.indexed (NativeSparseGroupGraph.graph rs embed height planning) false))
attribute [local irreducible] NativeCatalogBoundaries.catalog NativeSparseGroupGraph.graph NativeIntegerRouting.state
local notation "idx" => cache.ready.idx
local notation "cat" => NativeCatalogBoundaries.catalog rs
local notation "data" => NativeSparseGroupGraph.graph rs embed height planning
include dag in
theorem roots : cache.ready.roots.Perm ((idx).kids (NativeRosterChildren.root rs)).toList := by
  change cache.ready.roots.Perm (((idx).data.get (NativeRosterChildren.root rs)).toList)
  rw [cache.ready.sorted dag]
  rw [(idx).proper,NativeRosterDirectory.arrays_at,List.toList_toArray]
  unfold NativeBufferedForest.orderedRoots NativeRosterDirectory.lists NativeChildBuckets.bins
  simp only [BusinessIndex.bucketed_at]
  exact (NativeChildBuckets.ordered_perm (cat) (NativeBufferedRootOrder.rank (cat) data dag)).filter _

include full dag in
theorem partition : ((NativeDiscoveryHierarchy.forest rs embed height planning price fee cache full dag).flatMap Tree.leaves).Perm (List.finRange n) := by
  let index := NativeDiscoveryHierarchy.index rs embed height planning price fee cache full dag
  let visit (a : Member rs) := (NativeIndexedGroups.rebuild index a).leaves
  have parts : (cache.ready.roots.flatMap visit).Perm (cache.ready.roots.flatMap (fun a => a.val.tree.leaves)) :=
    List.Perm.flatMap_left cache.ready.roots (fun a _ => NativeIndexedGroups.leaves index a)
  have all := ((roots rs embed height planning price fee cache dag).map (fun a => a.val.tree)).trans (NativeRosterChildren.Compiled.roots idx)
  have ordered := List.Perm.flatMap_right Tree.leaves all
  rw [List.flatMap_map] at ordered
  have final := NativeForestVolume.all_names _ (NativeIntegerRouting.good rs)
  simpa only [NativeDiscoveryHierarchy.forest,List.flatMap_map,Function.comp_def,visit,index] using parts.trans (ordered.trans final)

end UndirectedSSSP.NativeDiscoveryForestPartition
