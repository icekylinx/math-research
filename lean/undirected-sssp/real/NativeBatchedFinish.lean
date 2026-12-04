import NativeDispatchIds

/-! Numerical finite-parent discovery. The two shared tables are
materialized outside all parent scans. A parent allocates only its
own adjacency vector and visited array, with no physical tree walks
or proof-level leg construction in its DFS. -/

noncomputable section
set_option maxHeartbeats 2200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeBatchedFinish
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMergeHierarchy (Tree Link)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeRosterDirectory (Compiled Parent)
open NativeShadowGroups (embed)
open NativeShadowRouting (planning)
open NativeFinishProgram (Arc)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "old" => NativeShadowMerge.records q limit
local notation "height" => NativeShadowGroups.height q limit
local notation "phys" => (NativePhysicalPreorder.run (NativeIntegerRouting.state old)).sites
variable (idx : Compiled (NativeShadowMerge.records q limit)) (data : NativeStoredShadow.Shared q limit)
local notation "sizes" => fun p => (idx.data.get p).size

structure Tables (idx : Compiled (NativeShadowMerge.records q limit)) (data : NativeStoredShadow.Shared q limit) where
  edges : NativeSourceDispatch.Table old (embed q) height (planning q limit)
  roots : Vector (List (NativeRootDispatch.Label (fun p => (idx.data.get p).size))) ((NativeCatalogBoundaries.catalog old).slots+1)
  retained : edges=NativeSharedPlanning.route old (embed q) height (planning q limit) data phys
  starts : roots=NativeRootDispatch.distribute (fun p => (idx.data.get p).size) (NativeDispatchIds.startPoint q limit idx) phys

def prepare (preorder : _) (physical : preorder=phys) (first : _) (named : first=NativeDispatchIds.startPoint q limit idx) :
    Tables q limit idx data :=
  ⟨NativeSharedPlanning.route old (embed q) height (planning q limit) data preorder,
    NativeRootDispatch.distribute sizes first preorder,by rw [physical],by rw [physical,named]⟩

variable (table : Tables q limit idx data)

def outgoing (p : Parent old) : NativeSCCDFS.Rows (idx.data.get p).size :=
  let kids := idx.kids p
  Vector.ofFn (fun i => (table.edges.get (address old (kids.get i))).filterMap
    (fun a => NativeRosterFinish.lookup old idx p a.val.head))

def roots (p : Parent old) := NativeRootDispatch.read sizes table.roots p

def order (p : Parent old) :=
  let rows := outgoing q limit idx data table p
  let seeds := roots q limit idx data table p
  let result := NativeSCCDFS.scan rows 0 (NativeSCCDFS.budget rows) (NativeSCCDFS.empty (idx.data.get p).size) seeds
  result.finished

def children (p : Parent old) :=
  let kids := idx.kids p
  (order q limit idx data table p).map kids.get

variable (a : Member (NativeShadowMerge.records q limit)) (l r : NativeRecordLegs.Outer q)
  (e : Link _ (NativeShadowMerge.Id q) Nat) (read : a.val.tree=.join l e r)
local notation "p" => address old a
local notation "D" => NativeRosterFinish.directory old idx a l r e read
local notation "f" => NativeCatalogTours.localData q limit a
local notation "qmax" => NativeShadowFinish.price q limit e.height
local notation "B" => NativeShadowFinish.buckets q limit idx a l r e read
local notation "P" => NativeFinishCertificate.program (D).children (f).cert (f).joined (f).unique (f).entry (f).located B
local notation "seeds" => NativeFinishCertificate.roots (D).children (f).cert (f).joined (f).entry (f).located (qmax).coe_nonneg

theorem outgoing_eq : outgoing q limit idx data table p=NativeFinishProgram.ids P :=
  NativeDispatchIds.ids old (embed q) height (planning q limit) data D (qmax:ℝ) (NativePlanningLegs.occurrence q limit)
    (NativeShadowFinish.cheap q limit idx a l r e read) (f).cert (f).joined (f).unique (f).entry (f).located phys table.edges
    table.retained (NativeSourceDispatch.sites q limit idx a l r e read)

theorem roots_eq : roots q limit idx data table p=(seeds).map Arc.target :=
  NativeDispatchIds.seeds q limit idx a l r e read _ rfl _ table.starts

theorem order_eq : order q limit idx data table p=NativeFinishSearch.order P seeds := by
  unfold order
  rw [outgoing_eq q limit idx data table a l r e read,roots_eq q limit idx data table a l r e read]
  have same := NativeFinishProgram.project P (NativeSCCDFS.budget (NativeFinishProgram.ids P))
    (NativeSCCDFS.empty (idx.data.get p).size) seeds
  change (NativeFinishSearch.outcome P seeds).state=_ at same
  dsimp only
  rw [←same]
  simpa only [NativeFinishSearch.order,NativeSCCDFS.empty,List.append_nil] using (NativeFinishSearch.outcome P seeds).subjects

theorem children_eq : children q limit idx data table p=
    NativeFinishRoster.children (NativeShadowFinish.build q limit idx a l r e read) (idx.kids p) := by
  rw [children,order_eq q limit idx data table a l r e read]
  let out := NativeShadowFinish.build q limit idx a l r e read
  have names : out.order.toList.map Prod.fst=NativeFinishSearch.order P seeds := by
    change (NativeFinishInstall.order P seeds _ _ _).toList.map Prod.fst=_
    simp [NativeFinishInstall.order,NativeFinishInstall.pairs,NativeFinishTimeline.array,NativeFinishSearch.order]
  change _=out.order.toList.map _
  rw [←names,List.map_map]
  rfl

/-- All parent adjacency vectors together contain at most the number
of physical source occurrences assigned to their children. -/
theorem row_bound (parent : Parent old) (i : Fin (idx.data.get parent).size) :
    ((outgoing q limit idx data table parent).get i).length≤
      (table.edges.get (address old ((idx.kids parent).get i))).length := by
  unfold outgoing
  rw [show (Vector.ofFn _).get i=_ from Vector.getElem_ofFn i.isLt]
  exact List.length_filterMap_le ..

end UndirectedSSSP.NativeBatchedFinish
