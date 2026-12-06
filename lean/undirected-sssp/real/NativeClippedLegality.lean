import NativeClippedPartitions

/-! Every fresh clipped quotient node is an interval in the old legal
leaf order. A retained strict-width planning occurrence ordered its two
original endpoints there. Disjoint intervals therefore order its actual
quotient endpoints, which forbids a cycle in the clipped sparse graph. -/
noncomputable section
namespace UndirectedSSSP.NativeClippedLegality
open scoped NNReal
open NativeMergeHierarchy (Tree Link Class Acyclic)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeClockGaps (Leg)
open NativeDiscoveryDirectory (Cache)
open NativeCheapSiblingOrder (CheapRow indexed)
open NativeSparseGroupGraph (Arc)
set_option quotPrecheck false
set_option maxHeartbeats 150000

section Intervals
variable {A : Type*} [DecidableEq A]
def Interval (xs : List A) (P : A → Prop) := ∃l m r,xs=l++m++r ∧ ∀z,P z ↔ z∈m

theorem bounds (xs : List A) (unique : xs.Nodup) (P : A→Prop) (iv : Interval xs P) :
    ∃l r : Nat,∀z,P z ↔ l≤xs.idxOf z ∧ xs.idxOf z<r := by
  obtain ⟨front,part,back,rfl,places⟩ := iv
  rw [List.append_assoc] at unique ⊢
  have apart := (List.nodup_append.mp unique).2.2
  refine ⟨front.length,front.length+part.length,fun z => (places z).trans ?_⟩
  by_cases inside : z∈front
  · rw [List.idxOf_append_of_mem inside]
    have low := List.idxOf_lt_length_iff.mpr inside
    exact ⟨fun mid => (apart _ inside _ (List.mem_append_left back mid) rfl).elim,fun range => (low.not_ge range.1).elim⟩
  · rw [List.idxOf_append_of_notMem inside]
    by_cases mid : z∈part
    · rw [List.idxOf_append_of_mem mid]
      have below := List.idxOf_lt_length_iff.mpr mid
      exact ⟨fun _ => by omega,fun _ => mid⟩
    · rw [List.idxOf_append_of_notMem mid]
      exact ⟨fun h => (mid h).elim,fun h => by omega⟩

theorem strictly (xs : List A) (clean : xs.Nodup) {x y} (earlier : [x,y].Sublist xs) : xs.idxOf x<xs.idxOf y := by
  have order : xs.Pairwise (fun u v => xs.idxOf u<xs.idxOf v) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj less
    simpa only [clean.idxOf_getElem] using less
  exact (List.pairwise_cons.mp (order.sublist earlier)).1 _ List.mem_cons_self
end Intervals

section Reference
variable {n v w b : Nat} {I D : Type*} [LinearOrder D]
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→D)
  (plan : Vector (ShadowCompiler.Row (Fin v) D) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (cache : Cache rs embed height plan price fee)
variable (full : (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites.Perm (List.finRange n))
  (dag : Acyclic (indexed (NativeSparseGroupGraph.graph rs embed height plan) false))
local notation "ix" => NativeDiscoveryHierarchy.index rs embed height plan price fee cache full dag
local notation "forest" => NativeDiscoveryHierarchy.forest rs embed height plan price fee cache full dag
local notation "sequence" => (forest).flatMap Tree.leaves

theorem referenceClass (cutoff : Nat) (x y : Fin n) :
    Class (NativeIntegerRouting.state rs) (·<cutoff) x y ↔ ∃t∈forest,t.Cut (·<cutoff) x y := by
  have mounted := ((NativeDiscoveryForestPartition.roots rs embed height plan price fee cache dag).map (fun a => a.val.tree)).trans
    (NativeRosterChildren.Compiled.roots cache.ready.idx)
  rw [NativeMergeHierarchy.class_in_forest]
  constructor
  · rintro ⟨t,read,inside⟩
    obtain ⟨u,stored,rfl⟩ := List.mem_map.mp (mounted.mem_iff.mpr read)
    exact ⟨NativeIndexedGroups.rebuild ix u,List.mem_map.mpr ⟨u,stored,rfl⟩,
      (NativeIndexedGroups.cuts ix u (·<cutoff) (fun a h => a.trans_lt h) x y).mpr inside⟩
  · rintro ⟨t,read,inside⟩
    obtain ⟨u,stored,rfl⟩ := List.mem_map.mp read
    exact ⟨u.val.tree,mounted.mem_iff.mp (List.mem_map_of_mem stored),
      (NativeIndexedGroups.cuts ix u (·<cutoff) (fun a h => a.trans_lt h) x y).mp inside⟩

theorem referenceInterval (cutoff : Nat) (x : Fin n) :
    Interval sequence (fun y => Class (NativeIntegerRouting.state rs) (·<cutoff) x y) := by
  let blocks := NativeCutComponents.cuts forest cutoff
  have same : blocks.flatMap Tree.leaves=sequence := NativeCutComponents.names forest cutoff
  have full_ := NativeDiscoveryForestPartition.partition rs embed height plan price fee cache full dag
  have clean := full_.nodup_iff.mpr (List.nodup_finRange _)
  have covers : x∈blocks.flatMap Tree.leaves := same ▸ full_.mem_iff.mpr (List.mem_finRange x)
  obtain ⟨t,seen,present⟩ := List.mem_flatMap.mp covers
  obtain ⟨left,right,spl,rest⟩ := List.eq_append_cons_of_mem seen
  refine ⟨left.flatMap Tree.leaves,t.leaves,right.flatMap Tree.leaves,?_,fun y => ?_⟩
  · rw [←same,spl,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  · exact (referenceClass rs embed height plan price fee cache full dag cutoff x y).trans
      (NativeCutComponents.component forest clean cutoff t seen x present y)
end Reference

variable {n m : Nat} (es : OriginalSSSP.Edges n m) (q : ℝ≥0) (conn : TruncatedPrim.Connected (OriginalLocal.tagged es))
  (s : Fin n) (j C : Nat) (pos : 0<C) (qp : 0<q) (span : NativeOrdinarySpanningHeader.Spans es q)
local notation "orig" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "oldH" => NativeSubatomClockRouting.price es conn s j C pos
local notation "place" => NativeSubatomSparseInput.place es conn s j
local notation "plan" => NativeSubatomSparseInput.planning es conn s j
local notation "price" => NativeSubatomClockDispatch.weight es conn s j
local notation "fee" => fun e => NativeSubatomScaleSource.fee es conn s j e.id
local notation "cache" => NativeSubatomClockDispatch.prepare es conn s j C pos
local notation "full" => NativeSubatomClockPhysical.preorder es conn s j C pos
local notation "oldDag" => NativeSubatomClockLayers.acyclic es conn s j C pos
local notation "order" => (NativeDiscoveryHierarchy.forest orig place oldH plan price fee cache full oldDag).flatMap Tree.leaves
local notation "src" => NativeOrdinarySpanningHeader.source es q conn s j C pos
local notation "H" => NativeClippedDiscovery.height es q conn s j C pos
local notation "B" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "arcs" => NativeSparseGroupGraph.graph src place H plan
local notation "cap" => NativeCatalogBoundaries.cut src

theorem band (a : Member src) (finite : (cap a).val≤B) :
    ∃lo hi : Nat,∀v,v∈a.val.tree.leaves ↔ lo≤(order).idxOf v ∧ (order).idxOf v<hi := by
  let x := NativeGroupKeys.anchor src a
  obtain ⟨c,_,real⟩ := NativeClippedPartitions.original es q conn s j C pos (cap a).val finite x
  let P := fun y => Class (NativeIntegerRouting.state orig) (·<c) x y
  have old := referenceInterval orig place oldH plan price fee cache full oldDag c x
  have clean := (NativeDiscoveryForestPartition.partition orig place oldH plan price fee cache full oldDag).nodup_iff.mpr (List.nodup_finRange _)
  obtain ⟨lo,hi,inside⟩ := bounds order clean P old
  refine ⟨lo,hi,fun v => ?_⟩
  have new := NativeGroupKeys.identifies src ([] : List (NativeBucketQueries.Ask _ _ Unit)) a v
  unfold NativeGroupKeys.name at new
  rw [NativeBucketReceipts.same] at new
  exact new.symm.trans ((real v).trans (inside v))

def rank (a : Member src) := if h : (cap a).val≤B then Classical.choose (band es q conn s j C pos a h) else 0

def key (i : Fin ((NativeCatalogBoundaries.catalog src).slots+1)) := by
  classical
  exact if h : ∃a,address src a=i then rank es q conn s j C pos (Classical.choose h) else 0

theorem key_at (a : Member src) : key es q conn s j C pos (address src a)=rank es q conn s j C pos a := by
  classical
  unfold key
  rw [dite_eq_left (show ∃b,address src b=address src a from ⟨a,rfl⟩)]
  exact congrArg _ (NativeGroupProjection.address_injective src (Classical.choose_spec (show ∃b,address src b=address src a from ⟨a,rfl⟩)))

include qp span in
theorem acyclic : Acyclic (indexed arcs false) := by
  let lookup := key es q conn s j C pos
  apply NativeSubatomSparseOrder.dag arcs (fun e => lookup e.tail) (fun e => lookup e.head) _ (fun _ _ _ _ same => congrArg lookup same)
  rintro e listed
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp listed
  let x := place ((plan).get a.id).tail
  let y := place ((plan).get a.id).head
  obtain ⟨lt,srcCut,dstCut,belongs,lands,different⟩ := NativeSparseGroupGraph.retained src place H plan a mem
  obtain ⟨apart,fate⟩ := NativeSubatomSparseQueries.landing src place H plan a mem
  have connected := NativeOrdinaryHeaderSource.connected (NativeSubatomClockRouting.unit es conn s j C pos) q orig
    (NativeOrdinarySpanningHeader.top es q conn s j) (NativeOrdinarySpanningHeader.connected es q conn s j qp span) x y
  obtain ⟨i,read,which⟩ : ∃i : Fin (B+1),NativeIntegerRouting.locate src x y=some i.val ∧ a.boundary=i.castSucc := by
    rcases fate with finite|⟨missing,_⟩
    · exact finite
    · exact (NativeIntegerRouting.outside src (fun _ => True) (fun _ h => h) x y apart missing connected).elim
  have actual : a.boundary=NativeSparseComplete.boundary src x y := by
    apply Fin.ext
    simp [which,NativeSparseComplete.boundary,read,NativeIntegerRouting.boundary]
  have limited : a.boundary.val≤B := which ▸ Nat.le_of_lt_succ i.isLt
  have lbound : (cap a.tail).val≤B := srcCut.symm ▸ limited
  have rbound : (cap a.head).val≤B := dstCut.symm ▸ limited
  have ordered := NativeDiscoveryLeafOrder.forward orig place oldH plan price fee cache full oldDag a.id apart
    ((actual ▸ lt).trans_le (NativeClippedPartitions.prices es q conn s j C pos qp span x y apart))
  have unique := (NativeDiscoveryForestPartition.partition orig place oldH plan price fee cache full oldDag).nodup_iff.mpr (List.nodup_finRange _)
  have before := strictly order unique ordered
  obtain ⟨m,scope⟩ := Classical.choose_spec (band es q conn s j C pos a.tail lbound)
  obtain ⟨n',reach⟩ := Classical.choose_spec (band es q conn s j C pos a.head rbound)
  have lo := (scope x).mp belongs
  have hi := (reach y).mp lands
  change lookup (address src a.tail)<lookup (address src a.head)
  simp only [lookup,key_at,rank,dite_eq_left lbound,dite_eq_left rbound]
  apply lt_of_not_ge
  intro reversed
  have inRight := (reach x).mpr ⟨reversed.trans lo.1,before.trans hi.2⟩
  have named (z) (inside : z∈a.head.val.tree.leaves) :=
    (NativeGroupKeys.identifies src ([] : List (NativeBucketQueries.Ask _ _ Unit)) a.head z).mpr inside
  have eq := (named x inRight).symm.trans (named y lands)
  rw [NativeBucketReceipts.same,dstCut,actual] at eq
  exact NativeSparseComplete.separate src x y apart eq

theorem oneRoot {N b : Nat} {I : Type} (rs : List (Link N I (Fin b))) (x : Fin N)
    (conn : ∀u v,Class (NativeIntegerRouting.state rs) (fun _ => True) u v) :
    (NativeCatalogBoundaries.trees rs).length≤1 := by
  let ts := NativeCatalogBoundaries.trees rs
  let state := NativeIntegerRouting.state rs
  have good := NativeIntegerRouting.good rs
  obtain ⟨r,t,stored,all⟩ := NativeOrdinaryMetricRoads.whole state good conn x
  have clean : (ts.flatMap Tree.leaves).Nodup := (NativeForestVolume.all_names state good).nodup_iff.mpr (List.nodup_finRange _)
  have seen : t∈ts := (NativeMergeHierarchy.mem_forest state t).mpr ⟨r,stored⟩
  have contains (u) (inside : u∈ts) : x∈u.leaves := by
    let p := NativeCertificateOrder.start u
    have eq := NativeGroupKeys.same_leaf Tree.leaves ts clean u t inside seen p.val p.property (all p.val)
    exact eq.symm ▸ all x
  change ts.length≤1
  cases val : ts with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons c cs =>
      have left := contains a (val ▸ List.mem_cons_self)
      have right := contains c (val ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      rw [val,List.flatMap_cons] at clean
      have apart := (List.nodup_append.mp clean).2.2
      exact (apart _ left _ (List.mem_flatMap.mpr ⟨c,List.mem_cons_self,right⟩) rfl).elim

private theorem shortPerm {A : Type*} (l r : List A) (p : l.Perm r) (small : r.length≤1) : l=r := by
  cases r with
  | nil => exact List.Perm.eq_nil p
  | cons a r =>
    cases r with
    | nil => exact List.perm_singleton.mp p
    | cons b bs => simp at small

local notation "feeAt" => fun e => NativeOrdinaryHeaderSource.grade (NativeSubatomScaleSource.fee es conn s j) (NativeSubatomExteriorBridges.fee es conn s j) e.id
local notation "actualCache" => NativeClippedDiscovery.cache src place H plan price feeAt
local notation "actualFull" => NativeClippedDiscovery.preorder es q conn s j C pos qp
local notation "dag" => acyclic es q conn s j C pos qp span

include span in
theorem ordered (i : Fin (plan).size)
    (distinct : place ((plan).get i).tail≠place ((plan).get i).head)
    (cheap : ((plan).get i).cost<H (NativeSparseComplete.boundary src (place ((plan).get i).tail) (place ((plan).get i).head))) :
    [place ((plan).get i).tail,place ((plan).get i).head].Sublist ((NativeClippedDiscovery.ordered es q conn s j C pos qp).flatMap Tree.leaves) := by
  let c := actualCache
  have covered := NativeDiscoveryForestPartition.roots src place H plan price feeAt c dag
  have list := NativeRosterChildren.Compiled.roots c.ready.idx
  have len := list.length_eq
  simp only [List.length_map] at len
  have small := oneRoot src (place (NativeWideBlocks.index (LocalCopies.native s .inward)))
    (NativeOrdinaryHeaderSource.connected (NativeSubatomClockRouting.unit es conn s j C pos) q orig
      (NativeOrdinarySpanningHeader.top es q conn s j) (NativeOrdinarySpanningHeader.connected es q conn s j qp span))
  have only := shortPerm _ _ covered (len.symm ▸ small)
  have raw := NativeDiscoveryLeafOrder.forward src place H plan price feeAt c actualFull dag i distinct cheap
  unfold NativeDiscoveryHierarchy.forest at raw
  rw [only] at raw
  exact raw

end UndirectedSSSP.NativeClippedLegality
