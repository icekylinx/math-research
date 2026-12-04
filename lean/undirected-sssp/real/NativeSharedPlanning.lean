import NativeFinishSelected

/-! Materialize the retained occurrence list and all physical-tail
buckets once. Parent processors receive an ordinary array and read
a leaf slot directly. A stable sweep over the global physical preorder
can then dispatch each occurrence once to its source child descriptor. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeSharedPlanning
open NativeMergeHierarchy (Link)
open NativeSparseGroupGraph (Arc)
open NativeGroupProjection (address)
variable {n v k b d : Nat} {I W X J : Type*} [LinearOrder W]
variable {graph : OriginalOutput.Graph X NNReal J} {pts : NativeClockGaps.Anchors (Fin n) X}
variable (records : List (Link n I (Fin b))) (embed : Fin v→Fin n)
  (height : Fin (b+1)→W) (planning : Vector (ShadowCompiler.Row (Fin v) W) k)

abbrev Retained := {r : Arc records k // r∈NativeSparseGroupGraph.run records embed height planning}

structure Cache where
  arcs : List (Arc records k)
  points : Vector (List (Retained records embed height planning)) n
  actual : arcs=NativeSparseGroupGraph.run records embed height planning
  placed : points=NativeFinishSelected.recordsAt records embed height planning

def prepare : Cache records embed height planning :=
  let retained := NativeSparseGroupGraph.run records embed height planning
  let atLeaf := BusinessIndex.bucketed
    (fun a : {r // r∈retained} => some (NativeFinishSelected.tail records embed planning a.val)) retained.attach
  ⟨retained,atLeaf,rfl,rfl⟩

variable (data : Cache records embed height planning)
variable {t : NativeMergeHierarchy.Tree n I Nat} (D : NativeFinishSelected.Directory records t d) (Q : ℝ)
  (physical : (i : Fin k) → NativeClockGaps.Leg graph pts (embed (planning.get i).tail) (embed (planning.get i).head))
  (fits : ∀a∈NativeSparseGroupGraph.run records embed height planning,∀i,a.tail=D.member i → (physical a.id).cost≤Q)

def buckets (i : Fin d) (x : Fin n) :=
  (data.points.get x).filterMap (NativeFinishSelected.accept records embed height planning D Q physical fits i x)

theorem buckets_eq : buckets records embed height planning data D Q physical fits=
    NativeFinishSelected.buckets records embed height planning D Q physical fits := by
  funext i x
  unfold buckets NativeFinishSelected.buckets
  rw [data.placed]

def route (order : List (Fin n)) :=
  let ordered := order.flatMap data.points.get
  BusinessIndex.bucketed (fun a : Retained records embed height planning => some (address records a.val.tail)) ordered

theorem route_at (order : List (Fin n)) (s : Fin ((NativeCatalogBoundaries.catalog records).slots+1)) :
    (route records embed height planning data order).get s=(order.flatMap data.points.get).filter
      (fun a => decide (address records a.val.tail=s)) := by
  simp [route,BusinessIndex.bucketed_at]

theorem occurrence (x : Fin n) (a : Retained records embed height planning) :
    a∈data.points.get x ↔ NativeFinishSelected.tail records embed planning a.val=x := by
  rw [data.placed]
  exact NativeFinishSelected.at_tail records embed height planning a x

theorem point_volume : (∑i : Fin n,(data.points.get i).length)=data.arcs.length := by
  rw [data.placed,data.actual,NativeFinishSelected.recordsAt]
  simpa only [List.length_attach] using NativeBucketQueries.bucket_volume
    (fun a : Retained records embed height planning => NativeFinishSelected.tail records embed planning a.val)
    (NativeSparseGroupGraph.run records embed height planning).attach

theorem route_volume (order : List (Fin n)) (all : order.Perm (List.finRange n)) :
    (∑s,( (route records embed height planning data order).get s).length)=data.arcs.length := by
  have scan := NativeBucketQueries.bucket_volume
    (fun a : Retained records embed height planning => address records a.val.tail) (order.flatMap data.points.get)
  change (∑s,((route records embed height planning data order).get s).length)=(order.flatMap data.points.get).length at scan
  rw [scan,List.length_flatMap]
  have perm := all.map (fun i => (data.points.get i).length)
  rw [perm.sum_eq,←List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange]
  exact point_volume records embed height planning data

end UndirectedSSSP.NativeSharedPlanning
