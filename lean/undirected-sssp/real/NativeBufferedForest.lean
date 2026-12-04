import NativeBatchRebuild

/-! Construct the working wide forest from cached records, heights and
planning data. The retained arcs, physical tree preorder, first-leaf
directory and both stable dispatch tables are shared by every parent. -/

noncomputable section
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeBufferedForest
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeGroupProjection (address)
open NativeRosterDirectory (Compiled)
open NativeGroupKeys (Member)
open NativeCatalogBoundaries (catalog)
open NativeSharedPlanning (Cache)
open NativeCheapSiblingOrder (CheapRow indexed)
variable {n v k b : Nat} {I W : Type*} [LinearOrder W]
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (level : Fin (b+1)→W)
  (plan : Vector (ShadowCompiler.Row (Fin v) W) k)

def initial (idx : Compiled rs) (label : NativeRootDispatch.Label (fun p => (idx.data.get p).size)) :=
  (NativeCertificateOrder.start ((idx.kids label.1).get label.2).val.tree).val

def tipAt (idx : Compiled rs) (stored : Vector (Option (Fin n)) ((catalog rs).slots+1))
    (label : NativeRootDispatch.Label (fun p => (idx.data.get p).size)) :=
  let child := (idx.kids label.1).get label.2
  (stored.get (address rs child)).getD (NativeGroupRosters.anchor child.val.tree)

theorem tip_eq (idx : Compiled rs) (stored : _) (proper : stored=NativeRootTips.table (NativeCatalogBoundaries.trees rs) ((catalog rs).slots+1)) :
    tipAt rs idx stored=initial rs idx := by
  subst stored
  funext a
  let child := (idx.kids a.1).get a.2
  have at_ := NativeRootTips.get (NativeCatalogBoundaries.trees rs) ((catalog rs).slots+1) child.val child.property
    (Nat.lt_succ_of_lt ((catalog rs).bounded child.val child.property))
  change (Option.getD ((NativeRootTips.table _ _).get _) _) = _
  rw [show (NativeRootTips.table (NativeCatalogBoundaries.trees rs) ((catalog rs).slots+1)).get (address rs child)=_
    from at_]
  rfl

def orderedRoots {sites c : Nat} {J X : Type*} [LinearOrder X] (cat : NativeForestCatalog.Catalog sites J)
    (rows : List (CheapRow c (cat.slots+1) X)) (dag : NativeMergeHierarchy.Acyclic (indexed rows false)) :=
  let adj := indexed rows false
  let reverse := indexed rows true
  let ranks := NativeMergeHierarchy.siblingRank adj reverse (NativeCheapSiblingOrder.transpose rows) dag
  let table := Vector.ofFn ranks
  (NativeChildBuckets.bins cat (NativeChildBuckets.ordered cat table)).get (Fin.last cat.slots)

structure Ready where
  idx : Compiled rs
  data : Cache rs embed level plan
  edges : NativeSourceDispatch.Table rs embed level plan
  seeds : Vector (List (NativeRootDispatch.Label (fun p => (idx.data.get p).size))) ((catalog rs).slots+1)
  members : List (Member rs)
  roots : List (Member rs)
  retained : edges=NativeSharedPlanning.route rs embed level plan data (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites
  located : seeds=NativeRootDispatch.distribute (fun p => (idx.data.get p).size) (initial rs idx)
    (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites
  roster : members=(catalog rs).entries.attach
  sorted : ∀dag,roots=orderedRoots (catalog rs) (NativeSparseGroupGraph.graph rs embed level plan) dag

def prepare (dag : NativeMergeHierarchy.Acyclic (indexed (NativeSparseGroupGraph.graph rs embed level plan) false)) :
    Ready rs embed level plan := by
  let state := NativeIntegerRouting.state rs
  let trees := NativeMergeHierarchy.forest state
  let cat := NativeForestCatalog.build trees (NativeIntegerRouting.ordered rs)
  let idx := NativeRosterDirectory.build rs
  let data := NativeSharedPlanning.prepare rs embed level plan
  let preorder := (NativePhysicalPreorder.run state).sites
  let source := NativeSharedPlanning.route rs embed level plan data preorder
  let tips := NativeRootTips.table trees (cat.slots+1)
  let first := tipAt rs idx tips
  let seeds := NativeRootDispatch.distribute (fun p => (idx.data.get p).size) first preorder
  let graph := data.arcs.map (NativeSparseGroupGraph.cheap rs plan)
  have graph_eq : graph=NativeSparseGroupGraph.graph rs embed level plan :=
    congrArg (List.map (NativeSparseGroupGraph.cheap rs plan)) data.actual
  let roots := orderedRoots cat graph (by rw [graph_eq];exact dag)
  refine ⟨idx,data,source,seeds,cat.entries.attach,roots,rfl,?_,rfl,?_⟩
  · exact congrArg (fun f => NativeRootDispatch.distribute (fun p => (idx.data.get p).size) f preorder) (tip_eq rs idx tips rfl)
  · intro _
    have matchGraph (g : _) (same : g=NativeSparseGroupGraph.graph rs embed level plan) (ok) :
        orderedRoots cat g ok=orderedRoots cat (NativeSparseGroupGraph.graph rs embed level plan) dag := by subst g;rfl
    exact matchGraph graph graph_eq _

open ExecutableFrontend (InputEdges SourceMask)
variable {N m : Nat} {es : InputEdges N m ℝ≥0} {s : Fin N} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
set_option quotPrecheck false
local notation "old" => NativeShadowMerge.records q limit
local notation "π" => NativeShadowGroups.embed q
local notation "scale" => NativeShadowGroups.height q limit
local notation "planning" => NativeShadowRouting.planning q limit

def rebuild (ready : Ready old π scale planning) :=
  let table : NativeBatchedFinish.Tables q limit ready.idx ready.data :=
    ⟨ready.edges,ready.seeds,ready.retained,ready.located⟩
  NativeBatchRebuild.assemble q limit ready.idx ready.data table ready.members ready.roster ready.roots
    (ready.sorted (NativeShadowGroups.acyclic q limit))

theorem rebuild_eq (ready : Ready old π scale planning) : rebuild q limit ready=
    NativeShadowLeafOrder.forest q limit ready.idx (NativeShadowChildren.build q limit ready.idx) :=
  NativeBatchRebuild.assemble_eq q limit ready.idx ready.data _ _ ready.roster _ (ready.sorted (NativeShadowGroups.acyclic q limit))

def prices (window : ReferenceGateWindows.Windows (NativeGateNames.names q+NativeGateCatalog.edgeSlots q)) (h : Fin ((NativeGateIndex.table q limit).values.size+2)) : NativeShadowGeometry.Price :=
  if h.val=0 then 0 else if h.val<window.values.size+1 then (window.value (h.val-1):NativeShadowGeometry.Price) else ⊤

def run :=
  let rows := NativeShadowRun.records q limit
  let window := NativeGateIndex.table q limit
  let plan := NativeShadowRouting.planning q limit
  let height := prices q limit window
  have req : rows=old := NativeShadowRun.exact q limit
  have heq : height=scale := rfl
  have identical := congrArg₂ (fun rs levels => Ready rs π levels plan) req heq
  let cache := prepare rows π height plan (by rw [req,heq];exact NativeShadowGroups.acyclic q limit)
  rebuild q limit (cast identical cache)

theorem legal (i : NativeShadowRouting.Occurrence q limit) (distinct : ((planning).get i).tail≠((planning).get i).head)
    (cheap : ((planning).get i).cost<scale (NativeWideSchedule.boundary q limit i)) :
    [π ((planning).get i).tail,π ((planning).get i).head].Sublist ((run q limit).flatMap Tree.leaves) := by
  unfold run
  rw [rebuild_eq]
  exact NativeWideSchedule.forward q limit _ _ i distinct cheap

theorem partition : ((run q limit).flatMap Tree.leaves).Perm (List.finRange _) := by
  unfold run
  rw [rebuild_eq]
  exact NativeWideSchedule.partition q limit _ _

end UndirectedSSSP.NativeBufferedForest
