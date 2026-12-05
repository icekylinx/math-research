import NativeMemorySparseReference
import NativeMemoryRetainedIndex

/-! Compile one occupied body/root roster into a shared sparse cache.
The real adjacent-LCA pass uses the supplied prepared root index and
the sorted anchors' stored offsets. No reference view is stored. -/

noncomputable section
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeMemorySparseBody
open NativeVirtualParents (Times)
open NativeVirtualRosters (nodeRoster lca)
open NativeClockQueries (Anchor sortAnchors candidates)
open NativeMemorySparseIndex (Cached)
open NativeMemoryTargets (Target target)
open AffordablePlacement (Container front rear)
open BarrierOrder (Before HeightOrdered)
open MarkTree (Site)
variable {g : MarkTree.Tree ℝ}

def intervals (g : MarkTree.Tree ℝ) : Times g := ⟨fun c => (front c,rear c),fun _ => rfl⟩

structure Body (g : MarkTree.Tree ℝ) where
  times : Times g
  bases : List (Site g)
  ordered : bases.Pairwise Before
  cache : Cached times (nodeRoster lca bases)

def build (idx : NativeClockLCA.Index g) (ready : idx=NativeClockLCA.prepare g) (times : Times g)
    (rows : List (A×Site g)) : Body g :=
  let sorted := sortAnchors rows
  let nodes := candidates idx sorted.1
  let cache := NativeMemoryRetainedIndex.build times nodes
  have same : nodes=nodeRoster lca (sorted.1.map Anchor.site) := by
    rw [show nodes=candidates idx sorted.1 from rfl,ready,NativeClockQueries.candidates_eq]
  ⟨times,sorted.1.map Anchor.site,NativeClockQueries.sortAnchors_dfs rows,
    Eq.mp (congrArg (Cached times) same) cache⟩

def reference (body : Body g) := NativeVirtualTree.build g body.bases

def query (body : Body g) (order : HeightOrdered g) (x : Site g) (entry : Nat)
    (correct : entry=front (Container.leaf x)) (dir : Option Bool) (fee : ℝ) : Target x :=
  NativeMemorySparseIndex.query body.times (nodeRoster lca body.bases) body.cache order x entry correct dir fee

theorem exact (body : Body g) (order : HeightOrdered g) (x : Site g) (entry : Nat)
    (correct : entry=front (Container.leaf x)) (dir : Option Bool) (fee : ℝ) :
    (query body order x entry correct dir fee).position=(target (reference body) order x dir fee).position :=
  NativeMemorySparseReference.exact body.times body.bases lca (fun _ _ => rfl) body.cache order body.ordered x entry correct dir fee

theorem reference_build (idx : NativeClockLCA.Index g) (ready : idx=NativeClockLCA.prepare g) (times : Times g)
    (rows : List (A×Site g)) : reference (build idx ready times rows)=NativeVirtualTree.build g (rows.map Prod.snd) := by
  change NativeVirtualTree.build g ((sortAnchors rows).1.map Anchor.site)=_
  apply NativeMemoryVirtualRoster.build_perm
  simpa only [List.map_map,Function.comp_def,NativeClockQueries.anchor] using
    (NativeClockQueries.sortAnchors_perm rows).map Anchor.site

theorem size (body : Body g) :
    (NativeVirtualParents.assemble body.times (nodeRoster lca body.bases)).parents.rows.length≤2*body.bases.length := by
  have bound := (NativeVirtualParents.assemble_work body.times (nodeRoster lca body.bases)).2.2.2
  have rows := congrArg List.length (NativeVirtualParents.assemble_rows body.times (nodeRoster lca body.bases))
  rw [List.length_map] at rows
  rw [NativeVirtualRosters.nodeRoster_size] at bound
  omega

theorem comparisons (body : Body g) (order : HeightOrdered g) (x : Site g) (entry : Nat)
    (correct : entry=front (Container.leaf x)) (dir : Option Bool) (fee : ℝ) :
    (query body order x entry correct dir fee).comparisons≤2*Accounting.bits (2*body.bases.length)+2 := by
  have actual := NativeMemorySparseIndex.comparisons body.times (nodeRoster lca body.bases) body.cache order x entry correct dir fee
  have bound := LocalCosts.bits_mono (size body)
  unfold query
  omega

theorem population (idx : NativeClockLCA.Index g) (ready : idx=NativeClockLCA.prepare g) (times : Times g)
    (rows : List (A×Site g)) : (build idx ready times rows).bases.length=rows.length := by
  change ((sortAnchors rows).1.map Anchor.site).length=rows.length
  rw [List.length_map,(NativeClockQueries.sortAnchors_perm rows).length_eq,List.length_map]

end UndirectedSSSP.NativeMemorySparseBody
