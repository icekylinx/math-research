import NativeSiblingParents
import NativeChildBuckets

/-! One array of compact child arrays and one global address-to-local
ordinal table. No parent allocates a workspace indexed by all children. -/
noncomputable section
namespace UndirectedSSSP.NativeRosterDirectory
open NativeMergeHierarchy (Tree Link)
open NativeCatalogBoundaries (catalog)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open scoped BigOperators
variable {n b : Nat} {I : Type*}

abbrev Parent (rows : List (Link n I (Fin b))) := Fin ((catalog rows).slots+1)

def lists (rows : List (Link n I (Fin b))) :=
  NativeChildBuckets.bins (catalog rows) (catalog rows).entries.attach

def arrays (rows : List (Link n I (Fin b))) := (lists rows).map List.toArray

theorem arrays_at (rows : List (Link n I (Fin b))) (p : Parent rows) :
    (arrays rows).get p=((lists rows).get p).toArray := Vector.getElem_map _ p.isLt

theorem listed (rows : List (Link n I (Fin b))) (p : Parent rows) (a : Member rows) :
    a∈(arrays rows).get p ↔ NativeForestCatalog.parent (catalog rows) a=p := by
  rw [arrays_at]
  simp [lists,NativeChildBuckets.bins,BusinessIndex.bucketed_at]

theorem unique (rows : List (Link n I (Fin b))) (p : Parent rows) :
    ((arrays rows).get p).toList.Nodup := by
  rw [arrays_at,List.toList_toArray,lists,NativeChildBuckets.bins,BusinessIndex.bucketed_at]
  exact (List.nodup_attach.mpr (List.Nodup.of_map NativeGroupRosters.Entry.node (catalog rows).unique)).filter _

theorem cells (rows : List (Link n I (Fin b))) :
    (∑p : Parent rows,((arrays rows).get p).size)=(catalog rows).entries.length := by
  simp_rw [arrays_at,List.size_toArray]
  exact (NativeChildBuckets.volume (catalog rows) (catalog rows).entries.attach).trans List.length_attach

abbrev Arrays (rows : List (Link n I (Fin b))) := Vector (Array (Member rows)) ((catalog rows).slots+1)
abbrev LabelOf (rows : List (Link n I (Fin b))) (data : Arrays rows) := (p : Parent rows) × Fin (data.get p).size
abbrev Label (rows : List (Link n I (Fin b))) := LabelOf rows (arrays rows)

def entryOf (rows : List (Link n I (Fin b))) (data : Arrays rows) (i : LabelOf rows data) : Member rows :=
  (data.get i.1)[i.2.val]

def entry (rows : List (Link n I (Fin b))) (i : Label rows) : Member rows :=
  entryOf rows (arrays rows) i

theorem entry_parent (rows : List (Link n I (Fin b))) (i : Label rows) :
    NativeForestCatalog.parent (catalog rows) (entry rows i)=i.1 :=
  (listed rows i.1 (entry rows i)).mp (Array.getElem_mem i.2.isLt)

theorem entry_injective (rows : List (Link n I (Fin b))) : Function.Injective (entry rows) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ eq
  have same : p=q := (entry_parent rows ⟨p,i⟩).symm.trans ((congrArg (NativeForestCatalog.parent (catalog rows)) eq).trans (entry_parent rows ⟨q,j⟩))
  subst q
  have atList : ((arrays rows).get p).toList[i.val]=((arrays rows).get p).toList[j.val] := by
    rw [Array.getElem_toList,Array.getElem_toList]
    exact eq
  have val : i.val=j.val := (unique rows p).getElem_inj_iff.mp atList
  have indices : i=j := Fin.ext val
  subst j
  rfl

def labelsOf (rows : List (Link n I (Fin b))) (data : Arrays rows) : List (LabelOf rows data) :=
  (List.finRange ((catalog rows).slots+1)).flatMap (fun p =>
    (List.finRange (data.get p).size).map (fun i => ⟨p,i⟩))

def labels (rows : List (Link n I (Fin b))) := labelsOf rows (arrays rows)

theorem all_labels (rows : List (Link n I (Fin b))) (i : Label rows) : i∈labels rows :=
  List.mem_flatMap.mpr ⟨i.1,List.mem_finRange _,List.mem_map.mpr ⟨i.2,List.mem_finRange _,rfl⟩⟩

theorem label_count (rows : List (Link n I (Fin b))) : (labels rows).length=(catalog rows).entries.length := by
  simp only [labels,labelsOf,List.length_flatMap,List.length_map,List.length_finRange]
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  exact cells rows

def bindingsOf (rows : List (Link n I (Fin b))) (data : Arrays rows) :=
  (labelsOf rows data).map (fun i => (address rows (entryOf rows data i),i))

def bindings (rows : List (Link n I (Fin b))) := bindingsOf rows (arrays rows)

def inverseOf (rows : List (Link n I (Fin b))) (data : Arrays rows) := NativeMergePointers.scatter (bindingsOf rows data)

def inverse (rows : List (Link n I (Fin b))) := inverseOf rows (arrays rows)

theorem read (rows : List (Link n I (Fin b))) (i : Label rows) :
    (inverse rows).get (address rows (entry rows i))=some i := by
  apply NativeMergePointers.scatter_read
  · exact List.mem_map.mpr ⟨i,all_labels rows i,rfl⟩
  · intro j seen
    obtain ⟨k,_,eq⟩ := List.mem_map.mp seen
    have entries := NativeGroupProjection.address_injective rows (congrArg Prod.fst eq)
    have same := entry_injective rows entries
    have output := congrArg Prod.snd eq
    exact output.symm.trans same

theorem covered (rows : List (Link n I (Fin b))) (a : Member rows) :
    ∃i : Label rows,(inverse rows).get (address rows a)=some i ∧ entry rows i=a ∧
      i.1=NativeForestCatalog.parent (catalog rows) a := by
  let p := NativeForestCatalog.parent (catalog rows) a
  have inside := (listed rows p a).mpr rfl
  obtain ⟨j,eq⟩ := Array.mem_iff_getElem.mp inside
  let i : Label rows := ⟨p,⟨j,eq.1⟩⟩
  have value : entry rows i=a := eq.2
  exact ⟨i,by rw [←value];exact read rows i,value,rfl⟩

def kidAt (rows : List (Link n I (Fin b))) := (inverse rows).map (fun i => i.map (fun a => a.2.val))

def kids (rows : List (Link n I (Fin b))) (p : Parent rows) :
    Vector (Member rows) ((arrays rows).get p).size := ⟨(arrays rows).get p,rfl⟩

theorem ordinal (rows : List (Link n I (Fin b))) (p : Parent rows) (i : Fin ((arrays rows).get p).size) :
    (kidAt rows).get (address rows ((kids rows p).get i))=some i.val := by
  have lookup := read rows ⟨p,i⟩
  change (inverse rows).get (address rows ((kids rows p).get i))=some ⟨p,i⟩ at lookup
  rw [kidAt,show (Vector.map (fun i : Option (Label rows) => i.map (fun a => a.2.val)) (inverse rows)).get
      (address rows ((kids rows p).get i))=((inverse rows).get (address rows ((kids rows p).get i))).map (fun a => a.2.val)
    from Vector.getElem_map _ (address rows ((kids rows p).get i)).isLt,lookup]
  rfl

/-- The runtime object stores both shared arrays. Its consumers read the
stored fields and never reconstruct the catalog or any other group. -/
structure Compiled (rows : List (Link n I (Fin b))) where
  data : Arrays rows
  back : Vector (Option (LabelOf rows data)) ((catalog rows).slots+1)
  proper : data=arrays rows
  exact : back=inverseOf rows data

def build (rows : List (Link n I (Fin b))) : Compiled rows :=
  let data := arrays rows
  ⟨data,inverseOf rows data,rfl,rfl⟩

def Compiled.kids {rows : List (Link n I (Fin b))} (index : Compiled rows) (p : Parent rows) :
    Vector (Member rows) (index.data.get p).size := ⟨index.data.get p,rfl⟩

def Compiled.kidAt {rows : List (Link n I (Fin b))} (index : Compiled rows) (a : Parent rows) : Option Nat :=
  (index.back.get a).map (fun i => i.2.val)

theorem Compiled.read {rows : List (Link n I (Fin b))} (index : Compiled rows)
    (p : Parent rows) (i : Fin (index.data.get p).size) :
    index.back.get (address rows ((index.kids p).get i))=some ⟨p,i⟩ := by
  rcases index with ⟨data,back,proper,exact_⟩
  subst data
  subst back
  exact NativeRosterDirectory.read rows ⟨p,i⟩

theorem Compiled.ordinal {rows : List (Link n I (Fin b))} (index : Compiled rows)
    (p : Parent rows) (i : Fin (index.data.get p).size) :
    index.kidAt (address rows ((index.kids p).get i))=some i.val := by
  rw [Compiled.kidAt,index.read p i]
  rfl

theorem Compiled.covered {rows : List (Link n I (Fin b))} (index : Compiled rows) (a : Member rows) :
    ∃i : LabelOf rows index.data,index.back.get (address rows a)=some i ∧ entryOf rows index.data i=a ∧
      i.1=NativeForestCatalog.parent (catalog rows) a := by
  rcases index with ⟨data,back,proper,exact_⟩
  subst data
  subst back
  exact NativeRosterDirectory.covered rows a

theorem Compiled.cells {rows : List (Link n I (Fin b))} (index : Compiled rows) :
    (∑p : Parent rows,(index.data.get p).size)=(catalog rows).entries.length := by
  rw [index.proper]
  exact NativeRosterDirectory.cells rows

end UndirectedSSSP.NativeRosterDirectory
