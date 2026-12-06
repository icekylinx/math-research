import NativeOldSourceCache

/-! Scatter already numbered source occurrences directly into the old
role fibers.  The input carries source words, so this implementation
never recovers a tree location while constructing the source cache. -/

noncomputable section
namespace UndirectedSSSP.NativeSourceRowBuckets
open NativeRoles (Address)
open NativeOldRegistration (base)
open NativeMarkedFiberJobs (Anchors marks slots location)
open NativeCopiedRows (Copy)
open OrderedCuts (Location)
open scoped BigOperators
variable {n : Nat} {V : Type*}

def table (rows : List (Address n × V)) : Vector (Array V) (8*n) :=
  (BusinessIndex.bucketed (fun row : Address n × V => some row.1.index) rows).map
    (fun xs => (xs.map Prod.snd).toArray)

def reader (rows : List (Address n × V)) (fallback : V) : Address n → Nat → V :=
  let stored := table rows
  fun a i => NativeOldSourceCache.clamp (stored.get (base a).index) fallback i

theorem bucket (rows : List (Address n × V)) (i : Fin (8*n)) :
    (table rows).get i=((rows.filter (fun row => decide (row.1.index=i))).map Prod.snd).toArray := by
  have stored : (table rows).get i=
      (((BusinessIndex.bucketed (fun row : Address n × V => some row.1.index) rows).get i).map Prod.snd).toArray :=
    Vector.getElem_map ..
  rw [stored,BusinessIndex.bucketed_at]
  simp only [Option.some.injEq]

theorem mapped {X : Type*} (key : X → Address n) (value : X → V) (xs : List X) (i : Fin (8*n)) :
    (table (xs.map (fun x => (key x,value x)))).get i=
      (((BusinessIndex.bucketed (fun x => some (key x).index) xs).get i).map value).toArray := by
  rw [bucket,BusinessIndex.bucketed_at]
  simp only [List.filter_map,List.map_map,Function.comp_def,Option.some.injEq]

variable {trees : Nat → MarkTree.Tree ℝ}

theorem refines (roots : Nat) (A : Anchors n trees) (source : Location trees → V) :
    table ((NativeOldFibers.emitted roots (marks A)).map (fun row => (row.1,source row.2)))=
      NativeOldSourceCache.table roots A source := by
  apply Vector.ext
  intro i hi
  let k : Fin (8*n) := ⟨i,hi⟩
  change (table _).get k=(NativeOldSourceCache.table roots A source).get k
  rw [mapped]
  have first : (NativeOldSourceCache.table roots A source).get k=
      ((NativeOldFibers.buckets roots (marks A)).get k).map source := Vector.getElem_map ..
  have second : (NativeOldFibers.buckets roots (marks A)).get k=
      (((BusinessIndex.bucketed (fun row : NativeOldFibers.Entry n trees => some row.1.index)
        (NativeOldFibers.emitted roots (marks A))).get k).map Prod.snd).toArray := Vector.getElem_map ..
  rw [first,second,List.map_toArray,List.map_map]
  rfl

theorem actual (roots : Nat) (A : Anchors n trees) (fallback : Location trees)
    (source : Location trees → V) (rows : List (Address n × V))
    (stored : rows=(NativeOldFibers.emitted roots (marks A)).map (fun row => (row.1,source row.2)))
    (a : Copy n (slots roots A)) :
    reader rows (source fallback) a.role a.slot.val=source (location roots A fallback a) := by
  rw [stored]
  unfold reader
  rw [refines]
  exact NativeOldSourceCache.actual roots A fallback source a

theorem volume (rows : List (Address n × V)) :
    (∑ i : Fin (8*n),((table rows).get i).size)=rows.length := by
  have each (i : Fin (8*n)) : ((table rows).get i).size=
      ((BusinessIndex.bucketed (fun row : Address n × V => some row.1.index) rows).get i).length := by
    have stored : (table rows).get i=
        (((BusinessIndex.bucketed (fun row : Address n × V => some row.1.index) rows).get i).map Prod.snd).toArray :=
      Vector.getElem_map ..
    rw [stored,List.size_toArray,List.length_map]
  simp_rw [each]
  exact NativeBucketQueries.bucket_volume (fun row : Address n × V => row.1.index) rows

end UndirectedSSSP.NativeSourceRowBuckets
