import NativeCatalogLeafOrder
import NativeBufferedRootOrder
import NativeDiscoveryHierarchy
import NativeSiblingParents
import NativeSparseComplete
import NativeShadowLeafOrder

/-! Every retained occurrence orders all leaves of its source sibling
before those of its destination sibling in the actual reconstructed
ordinary forest. This leaf order survives cutting off several upper
clock levels at one exterior width. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
namespace UndirectedSSSP.NativeDiscoveryLeafOrder
open scoped NNReal
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeMergeHierarchy (Tree Link Acyclic)
open NativeSCCDFS (Edge)
open NativeDiscoveryDirectory (Cache)
open NativeShadowLeafOrder (span cross)
variable {n v w b : Nat} {I D : Type*} [LinearOrder D]
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→D)
  (plan : Vector (ShadowCompiler.Row (Fin v) D) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (cache : Cache rs embed height plan price fee)
local notation "idx" => cache.ready.idx
local notation "cat" => NativeCatalogBoundaries.catalog rs
local notation "graph" => NativeSparseGroupGraph.graph rs embed height plan
local notation "adj" => NativeCheapSiblingOrder.indexed graph false
local notation "pre" => (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites
variable (full : (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites.Perm (List.finRange n))
  (dag : Acyclic (NativeCheapSiblingOrder.indexed (NativeSparseGroupGraph.graph rs embed height plan) false))
local notation "bank" => NativeDiscoveryHierarchy.index rs embed height plan price fee cache full dag
local notation "piece" => NativeIndexedGroups.rebuild bank
local notation "order" => (NativeDiscoveryHierarchy.forest rs embed height plan price fee cache full dag).flatMap Tree.leaves
local notation "rootList" => cache.ready.roots
local notation "dir" => NativeDiscoveryHierarchy.arrays rs embed height plan price fee cache
local notation "execute" => NativeDiscoveryDirectory.run rs embed height plan price fee cache

attribute [local irreducible] NativeCatalogBoundaries.catalog NativeSparseGroupGraph.graph NativeIntegerRouting.state

theorem inBucket (idx' : NativeRosterDirectory.Compiled rs) (a z : Member rs)
    (same : NativeForestCatalog.parent (NativeCatalogBoundaries.catalog rs) z=address rs a) :
    z∈(idx'.kids (address rs a)).toList := by
  obtain ⟨⟨q,i⟩,_,found,name⟩ := idx'.covered z
  have inQ : z∈(idx'.kids q).toList := found ▸ NativeRosterChildren.get_mem _ i
  have at_ : q=address rs a := name.trans same
  rw [at_] at inQ
  exact inQ

include full dag

theorem listed (a : Member rs) (l r : Tree n I Nat) (e : Link n I Nat) (stored : a.val.tree=.join l e r)
    (x : Member rs) (parent : x.val.parent=some (a.val.node,e.height)) : x∈(bank).children a e.height := by
  apply (NativeDiscoveryHierarchy.children rs embed height plan price fee cache a l r e stored full dag).mem_iff.mpr
  exact inBucket rs idx a x ((NativeRosterChildren.parent_group rs x a l r e stored).mpr parent)

theorem localOrder (a : Member rs) (l r : Tree n I Nat) (e : Link n I Nat) (stored : a.val.tree=.join l e r) :
    ((bank).children a e.height).Pairwise (fun x y => ¬Edge adj (address rs y) (address rs x)) := by
  let p := address rs a
  let start := cache.label ⟨p,⟨0,NativeRosterFinish.size_positive rs idx a l r e stored⟩⟩
  change (((dir).get p).filter _).Pairwise _
  apply List.Pairwise.filter
  rw [NativeDiscoveryHierarchy.named rs embed height plan price fee cache a l r e stored,List.pairwise_map]
  exact (NativeDiscoveryOccurrences.legal rs embed height plan price fee cache p full dag start).2

theorem retained (u : NativeSparseGroupGraph.Arc rs w) (used : u∈NativeSparseGroupGraph.run rs embed height plan) :
    [embed (plan.get u.id).tail,embed (plan.get u.id).head].Sublist order := by
  let earlier (a b : Member rs) := Edge adj (address rs a) (address rs b)
  have data := NativeSparseGroupGraph.retained rs embed height plan u used
  obtain ⟨_,_,_,atX,atY,diff⟩ := data
  have separate : u.tail≠u.head := fun h => diff (congrArg (address rs) h)
  have arc : earlier u.tail u.head := by
    apply (NativeCheapSiblingOrder.indexed_exact _ false _ _).mpr
    exact ⟨NativeSparseGroupGraph.cheap rs plan u,by unfold NativeSparseGroupGraph.graph;exact List.mem_map.mpr ⟨u,used,rfl⟩,rfl,rfl⟩
  have same := NativeSiblingParents.retained rs embed height plan u used
  have mounted : NativeCatalogLeafOrder.Mounted (cat) rootList := by
    intro a parent
    rw [cache.ready.sorted dag]
    exact (NativeBufferedRootOrder.member (cat) graph dag a).mpr parent
  have placed : NativeCatalogLeafOrder.Placed (cat) bank := by
    intro a q parent
    obtain ⟨z,node,l,e,r,stored,h⟩ := NativeGroupParents.exists_parent rs a q parent
    exact ⟨z,l,e,r,stored,node,h,listed rs embed height plan price fee cache full dag z l r e stored a (by rw [node,h];exact parent)⟩
  have result : [embed (plan.get u.id).tail,embed (plan.get u.id).head].Sublist (NativeCatalogLeafOrder.order (cat) bank rootList) := by
    cases parent : u.tail.val.parent with
    | none =>
      have sorted : (rootList).Pairwise (fun a b => ¬earlier b a) := by
        rw [cache.ready.sorted dag]
        exact NativeBufferedRootOrder.pairwise (cat) graph dag
      exact NativeCatalogLeafOrder.across (cat) bank rootList sorted separate arc (mounted u.tail parent) (mounted u.head (same.symm.trans parent)) _ _ atX atY
    | some q =>
      obtain ⟨z,node,l,e,r,stored,h⟩ := NativeGroupParents.exists_parent rs u.tail q parent
      have fixed : u.tail.val.parent=some (z.val.node,e.height) := by rw [node,h];exact parent
      have append := NativeCatalogLeafOrder.across (cat) bank _ (localOrder rs embed height plan price fee cache full dag z l r e stored) separate arc
        (listed rs embed height plan price fee cache full dag z l r e stored u.tail fixed)
        (listed rs embed height plan price fee cache full dag z l r e stored u.head (same.symm.trans fixed)) _ _ atX atY
      rw [←NativeCatalogLeafOrder.flattened (cat) bank z l r e stored] at append
      exact append.trans (NativeCatalogLeafOrder.inside (cat) bank rootList mounted placed z)
  change [embed (plan.get u.id).tail,embed (plan.get u.id).head].Sublist ((rootList).flatMap (fun a => (piece a).leaves)) at result
  simpa only [NativeDiscoveryHierarchy.forest,List.flatMap_map,Function.comp_def] using result

theorem forward (i : Fin w) (different : embed (plan.get i).tail≠embed (plan.get i).head)
    (cheap : (plan.get i).cost<height (NativeSparseComplete.boundary rs (embed (plan.get i).tail) (embed (plan.get i).head))) :
    [embed (plan.get i).tail,embed (plan.get i).head].Sublist order := by
  obtain ⟨u,used,id,_⟩ := NativeSparseComplete.retained rs embed height plan i different cheap
  simpa only [id] using retained rs embed height plan price fee cache full dag u used

end UndirectedSSSP.NativeDiscoveryLeafOrder
