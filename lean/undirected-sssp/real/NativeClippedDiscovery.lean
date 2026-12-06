import NativeOrdinarySpanningHeader
import NativeDiscoveryForestPartition
import NativeOrdinaryCappedTree

/-! Rebuild discovery at the exterior width. The new top bucket uses the
light spanning certificate; its DFS traverses only occurrences strictly
cheaper than that bucket. Sparse graph preparation and child coverage
are independent of the proof of topological legality. -/
noncomputable section
namespace UndirectedSSSP.NativeClippedDiscovery
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeCheapSiblingOrder (CheapRow indexed)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeRosterDirectory (Parent)
open NativeDiscoveryDirectory (Cache)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
set_option quotPrecheck false
set_option maxHeartbeats 1800000

def ranks {n v : Nat} {D : Type*} (rows : List (CheapRow v (n+1) D)) :=
  let components := NativeSCC.components (indexed rows false) (indexed rows true) (NativeCheapSiblingOrder.transpose rows)
  Vector.ofFn (fun x : Fin (n+1) => (⟨min (components.owner.get x).rev.val n,by omega⟩ : Fin (n+1)))

theorem ranked {n v : Nat} {D : Type*} (rows : List (CheapRow v (n+1) D)) (dag : NativeMergeHierarchy.Acyclic (indexed rows false)) :
    ranks rows=Vector.ofFn (NativeMergeHierarchy.siblingRank (indexed rows false) (indexed rows true) (NativeCheapSiblingOrder.transpose rows) dag) := by
  let k := NativeMergeHierarchy.siblingRank (indexed rows false) (indexed rows true) (NativeCheapSiblingOrder.transpose rows) dag
  apply Vector.ext
  intro i hi
  rw [ranks,Vector.getElem_ofFn,Vector.getElem_ofFn]
  apply Fin.ext
  change min (k ⟨i,hi⟩).val n=(k ⟨i,hi⟩).val
  exact min_eq_left (Nat.lt_succ_iff.mp (k ⟨i,hi⟩).isLt)

/-- Before the final cap level, the rebuilt union-find classes contain
exactly the old links below both the ordinal cutoff and the exterior width. -/
theorem lowerClasses {n b : Nat} {I J : Type} (unit : Fin b→ℝ≥0) (q : ℝ≥0)
    (low : List (Link n I (Fin b))) (high : List (Link n J Unit))
    (k : Nat) (bound : k≤b) (x y : Fin n) :
    NativeMergeHierarchy.Class (NativeIntegerRouting.state (NativeOrdinaryHeaderSource.rows unit q low high)) (·<k) x y ↔
      Bottleneck.Path (NativeMergeHierarchy.Arc low (fun i => i.val<k ∧ unit i<q)) x y := by
  rw [NativeIntegerRouting.state,NativeIntegerMerge.exact _ _ NativeIntegerRouting.ascending _ (fun a h => a.trans_lt h)]
  constructor
  · apply Bottleneck.Path.mono
    rintro u v ⟨e,mem,small,ends⟩
    rw [NativeBucketQueries.levels_read] at small
    rcases List.mem_append.mp mem with inLow|inHigh
    · obtain ⟨a,listed,eq⟩ := List.mem_filterMap.mp inLow
      unfold NativeOrdinaryHeaderSource.lower at eq
      split at eq
      next hit =>
        obtain rfl := Option.some.inj eq
        exact ⟨a,listed,⟨small,hit⟩,ends.imp (fun h => ⟨h.1.symm,h.2.symm⟩) (fun h => ⟨h.2.symm,h.1.symm⟩)⟩
      next => contradiction
    · obtain ⟨f,_,rfl⟩ := List.mem_map.mp inHigh
      exact (Nat.not_lt_of_ge bound small).elim
  · apply Bottleneck.Path.mono
    rintro u v ⟨a,listed,⟨small,hit⟩,ends⟩
    let e : Link n (I⊕J) (Fin (b+1)) := ⟨a.tail,a.head,.inl a.id,a.height.castSucc⟩
    have kept : NativeOrdinaryHeaderSource.lower (J:=J) unit q a=some e := by simp [NativeOrdinaryHeaderSource.lower,hit,e]
    refine ⟨e,List.mem_append_left _ (List.mem_filterMap.mpr ⟨a,listed,kept⟩),?_,
      ends.imp (fun h => ⟨h.1.symm,h.2.symm⟩) (fun h => ⟨h.2.symm,h.1.symm⟩)⟩
    rwa [NativeBucketQueries.levels_read]

section Directory
variable {n v w b : Nat} {I D : Type*} [LinearOrder D]
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (level : Fin (b+1)→D)
  (plan : Vector (ShadowCompiler.Row (Fin v) D) w)

def ready : NativeBufferedForest.Ready rs embed level plan := by
  let state := NativeIntegerRouting.state rs
  let trees := NativeMergeHierarchy.forest state
  let cat := NativeCatalogBoundaries.catalog rs
  let idx := NativeRosterDirectory.build rs
  let data := NativeSharedPlanning.prepare rs embed level plan
  let preorder := (NativePhysicalPreorder.run state).sites
  let source := NativeSharedPlanning.route rs embed level plan data preorder
  let tips := NativeRootTips.table trees (cat.slots+1)
  let first := NativeBufferedForest.tipAt rs idx tips
  let seeds := NativeRootDispatch.distribute (fun p => (idx.data.get p).size) first preorder
  let rows := data.arcs.map (NativeSparseGroupGraph.cheap rs plan)
  have graph_eq : rows=NativeSparseGroupGraph.graph rs embed level plan :=
    congrArg (List.map (NativeSparseGroupGraph.cheap rs plan)) data.actual
  let roots := (NativeChildBuckets.bins cat (NativeChildBuckets.ordered cat (ranks rows))).get (Fin.last cat.slots)
  refine ⟨idx,data,source,seeds,cat.entries.attach,roots,rfl,?_,rfl,?_⟩
  · exact congrArg (fun f => NativeRootDispatch.distribute (fun p => (idx.data.get p).size) f preorder)
      (NativeBufferedForest.tip_eq rs idx tips rfl)
  · intro dag
    unfold roots
    rw [graph_eq]
    exact congrArg (fun table => (NativeChildBuckets.bins cat (NativeChildBuckets.ordered cat table)).get (Fin.last cat.slots)) (ranked _ dag)

variable (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)

def cache : Cache rs embed level plan price fee := by
  let data := ready rs embed level plan
  let tips := NativeRootTips.table (NativeCatalogBoundaries.trees rs) ((NativeCatalogBoundaries.catalog rs).slots+1)
  let sites := Vector.ofFn embed
  let costs := Vector.ofFn price
  let wires := Vector.ofFn fun i : Fin w =>
    let r := plan.get i
    (sites.get r.tail,sites.get r.head,costs.get i)
  refine ⟨data,NativeBufferedForest.tipAt rs data.idx tips,wires.get,
    NativeCertificateMetricCache.query (NativeIntegerRouting.state rs) (NativeIntegerRouting.good rs) fee,
    NativeBufferedForest.tip_eq rs data.idx tips rfl,?_,rfl⟩
  intro i
  change (Vector.ofFn _).get i=_
  rw [show (Vector.ofFn _).get i=_ from Vector.getElem_ofFn i.isLt]
  exact congrArg₂ Prod.mk (Vector.getElem_ofFn (plan.get i).tail.isLt)
    (congrArg₂ Prod.mk (Vector.getElem_ofFn (plan.get i).head.isLt) (Vector.getElem_ofFn i.isLt))

variable (c : Cache rs embed level plan price fee)
variable (full : (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites.Perm (List.finRange n))
local notation "idx" => c.ready.idx
local notation "cat" => NativeCatalogBoundaries.catalog rs
local notation "kids" => (idx).kids
local notation "arrays" => NativeDiscoveryHierarchy.arrays rs embed level plan price fee c
local notation "rows" => NativeDiscoveryDirectory.outgoing rs embed level plan price fee c
local notation "seeds" => NativeDiscoveryDirectory.roots rs embed level plan price fee c
local notation "run" => NativeDiscoveryDirectory.run rs embed level plan price fee c

include full in
theorem marked (p : Parent rs) (start : Fin n) :
    ((run p start).marks.map Prod.fst).Perm (List.finRange ((idx).data.get p).size) := by
  have amount := NativeDiscoveryVolume.seed_count rs embed level plan price fee c full p
  have all (i : Fin ((idx).data.get p).size) : i∈(seeds p).map NativePricedDiscovery.Arc.target := by
    rw [NativeDiscoveryDirectory.seeds,c.ready.located,NativeRootDispatch.read_at]
    exact List.mem_flatMap.mpr ⟨_,full.mem_iff.mpr (List.mem_finRange _),List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true rfl⟩⟩
  have t := NativeDiscoveryOrder.recorded (rows p) c.dist start (seeds p) (by omega)
  exact (List.perm_ext_iff_of_nodup (NativeFinishSearch.unique t) (List.nodup_finRange _)).mpr
    (fun i => ⟨fun _ => List.mem_finRange _,fun _ => (t.post_mem i).mpr ⟨t.tasks (all i),by simp [NativeSCCDFS.Seen]⟩⟩)

def index : NativeChildBuckets.Index cat := by
  refine ⟨arrays,?_⟩
  intro a l e r stored
  let p := address rs a
  let start := c.label ⟨p,⟨0,NativeRosterFinish.size_positive rs idx a l r e stored⟩⟩
  have perm := (marked rs embed level plan price fee c full p start).map (kids p).get
  have same : (List.finRange ((idx).data.get p).size).map (kids p).get=(kids p).toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,Vector.getElem_toList]
      rfl
  rw [same] at perm
  have order := NativeDiscoveryHierarchy.named rs embed level plan price fee c a l r e stored
  have legal : (NativeChildBuckets.lookup cat arrays a e.height).Perm (kids p).toList := by
    change (((arrays).get p).filter _).Perm _
    rw [order,List.filter_eq_self.mpr ?_]
    · exact perm
    intro child member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    obtain ⟨q,lookup,_,parent⟩ := (idx).covered ((kids p).get i)
    have anchor := parent.symm.trans (congrArg Sigma.fst (Option.some.inj (lookup.symm.trans ((idx).read p i))))
    exact decide_eq_true ((NativeRosterChildren.parent_group rs _ a l r e stored).mp anchor)
  exact (legal.map (fun q => q.val.tree)).trans (NativeRosterChildren.Compiled.children idx a l r e stored)

def forest :=
  let parts := index rs embed level plan price fee c full
  ((kids (NativeRosterChildren.root rs)).toList).map (NativeIndexedGroups.rebuild parts)

theorem partition : ((forest rs embed level plan price fee c full).flatMap Tree.leaves).Perm (List.finRange n) := by
  let ix := index rs embed level plan price fee c full
  let starts := (kids (NativeRosterChildren.root rs)).toList
  let visit (a : Member rs) := (NativeIndexedGroups.rebuild ix a).leaves
  have parts : (starts.flatMap visit).Perm (starts.flatMap (fun a => a.val.tree.leaves)) :=
    List.Perm.flatMap_left starts (fun a _ => NativeIndexedGroups.leaves ix a)
  have order := List.Perm.flatMap_right Tree.leaves (NativeRosterChildren.Compiled.roots idx)
  rw [List.flatMap_map] at order
  simpa only [forest,List.flatMap_map,Function.comp_def,starts,ix,visit] using
    parts.trans (order.trans (NativeForestVolume.all_names _ (NativeIntegerRouting.good rs)))
end Directory

variable {n m : Nat} (es : Edges n m) (q : ℝ≥0) (conn : Connected (OriginalLocal.tagged es))
  (s : Fin n) (j C : Nat) (pos : 0<C) (qp : 0<q)
set_option quotPrecheck false
local notation "U" => NativeSubatomClockRouting.unit es conn s j C pos
local notation "E" => NativeOrdinarySpanningHeader.source es q conn s j C pos
local notation "st" => NativeIntegerRouting.state E
local notation "site" => NativeSubatomSparseInput.place es conn s j
local notation "plan" => NativeSubatomSparseInput.planning es conn s j
local notation "weight" => NativeSubatomClockDispatch.weight es conn s j
local notation "fee" => NativeOrdinaryHeaderSource.grade (NativeSubatomScaleSource.fee es conn s j) (NativeSubatomExteriorBridges.fee es conn s j)
local notation "period" => NativeOrdinaryHeaderSource.width U q
local notation "B" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "pts" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "net" => NativeOrdinaryWriters.graph (OriginalSSSP.Graph es) (pts).site (NativeSubatomBusinessRows.wires es conn s j)

def height (i : Fin ((B+1)+1)) : NativeLocalGatePass.Price := Fin.lastCases ⊤ (fun a => (period a:NativeLocalGatePass.Price)) i
local notation "H" => height es q conn s j C pos
local notation "data" => cache E site H plan weight (fun e => fee e.id)

def legs : NativeCertificateOrder.Edges st net pts := fun r t read e mem =>
  ⟨fee e.id,Classical.choice (NativeOrdinarySpanningHeader.roadsAt es q conn s j C pos qp r t read e mem),0,by simp [NativeSubatomPositiveRoutes.anchors]⟩

include qp in
theorem preorder : (NativePhysicalPreorder.run st).sites.Perm (List.finRange _) :=
  NativePhysicalPreorder.partition st (NativeIntegerRouting.good E) (legs es q conn s j C pos qp)
local notation "full" => preorder es q conn s j C pos qp

def packet := NativeDiscoveryPacketCatalog.parent E site H plan weight (fun e => fee e.id) period data
  (legs es q conn s j C pos qp) (fun _ _ _ _ _ => by simp [legs,NativeClockGaps.Leg.cost])
  (fun i => by
    let l := NativeSubatomPlanningLegs.occurrence es conn s j i
    exact ⟨⟨l.horizontal,NativeOrdinaryWriters.lift _ _ _ l.path,l.vertical,l.shift⟩,NativeSubatomPlanningLegs.cost es conn s j i⟩)
  full (fun _ => Fin.lastCases_castSucc ..) (NativeSubatomClockPackets.weights es conn s j)

/-- Counts the actual marked DFS data used by the rebuilt child directory.
The bound includes every unused catalog address and recorded child mark. -/
def operations := NativeDiscoveryTables.work E site H plan weight (fun e => fee e.id) data

include qp in
theorem discovery_work : operations es q conn s j C pos≤48*m+184*n+3 := by
  let x := site (NativeWideBlocks.index (LocalCopies.native s .inward))
  have work := NativeDiscoveryTables.measured E site H plan weight (fun e => fee e.id) data full x
  have arcs : (data).ready.data.arcs.length≤8*m+4*n := by
    rw [(data).ready.data.actual]
    simpa only [NativeSparseGroupGraph.graph,List.length_map] using (NativeSparseGroupGraph.count E site H plan).trans (NativeSubatomProgram.row_count es conn s j)
  have bounds := NativeForestCatalog.linear (NativeCatalogBoundaries.trees E) (NativeIntegerRouting.ordered E)
    (NativeForestVolume.all_names st (NativeIntegerRouting.good E))
  let k := (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
  have names : k≤4*n+n := by
    have inj : Function.Injective (NativeSubatomPositiveRoutes.rep es conn s j) := fun a b eq =>
      (NativeSubatomPositiveRoutes.owner es conn s j a).symm.trans ((congrArg (NativeSubatomZeroNames.cell es conn s j) eq).trans (NativeSubatomPositiveRoutes.owner es conn s j b))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  change (NativeCatalogBoundaries.catalog E).slots≤2*k ∧ (NativeCatalogBoundaries.catalog E).entries.length≤2*k ∧ _ at bounds
  change operations es q conn s j C pos≤_ at work
  omega

def ordered := forest E site H plan weight (fun e => fee e.id) data full

theorem all : ((ordered es q conn s j C pos qp).flatMap Tree.leaves).Perm (List.finRange _) :=
  partition E site H plan weight (fun e => fee e.id) data full

local notation "start" => NativeSubatomBusinessRows.handle es conn s j (LocalCopies.native s .inward)

def tree := NativeOrdinaryCappedTree.packed (q:ℝ) (fun h => (NativeDiscoveryPacketCatalog.level period h:ℝ))
  start (ordered es q conn s j C pos qp)

theorem complete : (tree es q conn s j C pos qp).leaves.Perm (List.finRange _) :=
  NativeOrdinaryCappedTree.packed_all _ _ _ _ (all es q conn s j C pos qp)

theorem widths : CompleteNativeGrid.PositiveWidths ((tree es q conn s j C pos qp).erase (fun _ => true)) :=
  NativeOrdinaryCappedTree.real _ _ _ (NativeOrdinaryCappedTree.positive _ _ (show (0:ℝ)<q from qp) _ _)

end UndirectedSSSP.NativeClippedDiscovery
