import NativeMeetingChildren
import NativeReportIndex

/-! Structural child descriptors and numbered planning requests share one
actual union-find sweep. Their responses occupy disjoint portions of one
direct-address result array. -/
noncomputable section
namespace UndirectedSSSP.NativeGroupRequests
open NativeMergeHierarchy (Link)
open NativeBucketQueries (Ask)
open NativeCatalogBoundaries (catalog cut)
open NativeGroupKeys (Member anchor)
variable {n b d : Nat} {I : Type*}

def structural (rows : List (Link n I (Fin b))) (a : Member rows) : Ask n b (Fin ((catalog rows).slots+d)) :=
  ⟨(NativeForestCatalog.node (catalog rows) a).castAdd d,cut rows a,anchor rows a,anchor rows a⟩

def shift (slots : Nat) (a : Ask n b (Fin d)) : Ask n b (Fin (slots+d)) :=
  ⟨a.id.natAdd slots,a.cut,a.tail,a.head⟩

def queries (rows : List (Link n I (Fin b))) (extra : List (Ask n b (Fin d))) :=
  let current := catalog rows
  let slots := current.slots
  current.entries.attach.map (structural rows)++extra.map (shift slots)

theorem unique (rows : List (Link n I (Fin b))) (extra : List (Ask n b (Fin d)))
    (numbered : (extra.map Ask.id).Nodup) : ((queries rows extra).map Ask.id).Nodup := by
  simp only [queries,List.map_append,List.map_map]
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · have distinct : (catalog rows).entries.Nodup := List.Nodup.of_map NativeGroupRosters.Entry.node (catalog rows).unique
    apply (List.nodup_attach.mpr distinct).map
    intro a z eq
    apply NativeForestCatalog.node_injective (catalog rows)
    apply Fin.ext
    exact congrArg (fun i : Fin ((catalog rows).slots+d) => i.val) eq
  · change (extra.map (fun a => a.id.natAdd (catalog rows).slots)).Nodup
    simpa only [List.map_map,Function.comp_def] using numbered.map (Fin.natAdd_injective d (catalog rows).slots)
  · intro i atLeft j atRight eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp atLeft
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp atRight
    have val := congrArg Fin.val eq
    have low := (NativeForestCatalog.node (catalog rows) a).isLt
    change a.val.node=(catalog rows).slots+q.id.val at val
    change a.val.node<(catalog rows).slots at low
    omega

def build (rows : List (Link n I (Fin b))) (extra : List (Ask n b (Fin d))) :=
  NativeReportIndex.build id rows (queries rows extra)

theorem structural_read (rows : List (Link n I (Fin b))) (extra : List (Ask n b (Fin d)))
    (numbered : (extra.map Ask.id).Nodup) (a : Member rows) :
    (build rows extra).get (structural (d:=d) rows a).id=some
      (NativeGroupKeys.name rows (queries rows extra) a,NativeGroupKeys.name rows (queries rows extra) a) := by
  apply NativeReportIndex.read id rows (queries rows extra) (unique rows extra numbered) (structural rows a)
  exact List.mem_append_left _ (List.mem_map.mpr ⟨a,List.mem_attach _ _,rfl⟩)

theorem request_read (rows : List (Link n I (Fin b))) (extra : List (Ask n b (Fin d)))
    (numbered : (extra.map Ask.id).Nodup) (a : Ask n b (Fin d)) (present : a∈extra) :
    (build rows extra).get (a.id.natAdd (catalog rows).slots)=some
      (NativeBucketReceipts.representative rows (queries rows extra) a.cut.val a.tail,
       NativeBucketReceipts.representative rows (queries rows extra) a.cut.val a.head) := by
  apply NativeReportIndex.read id rows (queries rows extra) (unique rows extra numbered) (shift (catalog rows).slots a)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨a,present,rfl⟩)

def groupKey (rows : List (Link n I (Fin b)))
    (results : Vector (Option (Fin n × Fin n)) ((catalog rows).slots+d)) (a : Member rows) :=
  (cut rows a,((results.get (structural (d:=d) rows a).id).getD (anchor rows a,anchor rows a)).1)

theorem key_read (rows : List (Link n I (Fin b))) (extra : List (Ask n b (Fin d)))
    (numbered : (extra.map Ask.id).Nodup) (a : Member rows) :
    groupKey rows (build rows extra) a=NativeGroupKeys.key rows (queries rows extra) a := by
  unfold groupKey
  rw [structural_read rows extra numbered]
  rfl

theorem count (rows : List (Link n I (Fin b))) (extra : List (Ask n b (Fin d))) :
    (queries rows extra).length≤2*n+extra.length := by
  have bound := NativeForestCatalog.linear (NativeCatalogBoundaries.trees rows) (NativeIntegerRouting.ordered rows)
    (NativeForestVolume.all_names _ (NativeIntegerRouting.good rows))
  simp only [queries,List.length_append,List.length_map,List.length_attach]
  exact Nat.add_le_add_right bound.2.1 _

theorem parent_reads (rows : List (Link n I (Fin b))) (extra : List (Ask n b (Fin d))) :
    (NativeMergeObserver.run (NativeMergeHierarchy.initial n)
      (NativeBucketQueries.program rows (queries rows extra))).reads≤
      16*(rows.length+2*n+extra.length)+n*(Accounting.L n+3) := by
  have work := NativeBucketQueries.parent_reads rows (queries rows extra)
  have volume := count rows extra
  omega

end UndirectedSSSP.NativeGroupRequests
