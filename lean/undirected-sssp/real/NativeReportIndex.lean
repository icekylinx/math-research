import NativeIntegerBuckets
import NativeBucketReceipts
import NativeMergePointers

/-! Scatter the emitted component receipts into their integer request
addresses. Each answer is read directly from the one executed sweep. -/
namespace UndirectedSSSP.NativeReportIndex
open NativeMergeHierarchy (State Link)
open NativeMergeObserver (Event Report run)
open NativeBucketQueries (Ask observation)
variable {n b c : Nat} {I Q : Type*}

def ids (es : List (Event n I Nat Q)) : List Q :=
  es.filterMap (fun e => match e with | .link _ => none | .inspect id _ _ => some id)

theorem report_ids (s : State n I Nat) (es : List (Event n I Nat Q)) :
    (run s es).reports.map Report.id=ids es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => cases e <;> simp [run,ids,ih]

theorem program_ids (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) :
    ids (NativeBucketQueries.program rows qs)=
      (NativeIntegerBuckets.order Ask.cut qs).map Ask.id := by
  simp only [ids,NativeBucketQueries.program,List.filterMap_flatMap,NativeBucketQueries.emit,
    List.filterMap_append,List.filterMap_map,observation,Function.comp_def]
  simp only [List.filterMap_none,List.append_nil]
  change _=((List.finRange (b+1)).flatMap (NativeBucketQueries.queriesAt qs).get).map Ask.id
  rw [List.map_flatMap]
  congr 1
  funext i
  exact congrFun (List.filterMap_eq_map (f:=Ask.id)) _

theorem permutation (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) :
    ((run (NativeMergeHierarchy.initial n) (NativeBucketQueries.program rows qs)).reports.map Report.id).Perm
      (qs.map Ask.id) := by
  rw [report_ids,program_ids]
  exact (NativeIntegerBuckets.perm Ask.cut qs).map Ask.id

def entries (address : Q → Fin c) (rs : List (Report n Q)) : List (Fin c × (Fin n × Fin n)) :=
  rs.map (fun r => (address r.id,(r.left,r.right)))

def build (address : Q → Fin c) (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) :=
  let reports := (run (NativeMergeHierarchy.initial n) (NativeBucketQueries.program rows qs)).reports
  NativeMergePointers.scatter (entries address reports)

theorem read (address : Q → Fin c) (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q))
    (unique : (qs.map (fun a => address a.id)).Nodup) (a : Ask n b Q) (present : a∈qs) :
    (build address rows qs).get (address a.id)=some
      (NativeBucketReceipts.representative rows qs a.cut.val a.tail,
       NativeBucketReceipts.representative rows qs a.cut.val a.head) := by
  let rs := (run (NativeMergeHierarchy.initial n) (NativeBucketQueries.program rows qs)).reports
  let r : Report n Q := ⟨a.id,NativeBucketReceipts.representative rows qs a.cut.val a.tail,
    NativeBucketReceipts.representative rows qs a.cut.val a.head⟩
  have received : r∈rs := NativeBucketReceipts.received rows qs a present
  have allUnique : (rs.map (fun x => address x.id)).Nodup := by
    have perm := (permutation rows qs).map address
    simp only [List.map_map,Function.comp_def] at perm
    exact perm.nodup_iff.mpr unique
  apply NativeMergePointers.scatter_read
  · exact List.mem_map.mpr ⟨r,received,rfl⟩
  · intro pair listed
    obtain ⟨other,seen,eq⟩ := List.mem_map.mp listed
    have same : other=r := List.inj_on_of_nodup_map allUnique seen received (congrArg Prod.fst eq)
    subst other
    exact (congrArg Prod.snd eq).symm

theorem count (address : Q → Fin c) (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) :
    (entries address (run (NativeMergeHierarchy.initial n) (NativeBucketQueries.program rows qs)).reports).length=qs.length := by
  have count := (permutation rows qs).length_eq
  simpa only [entries,List.length_map] using count

end UndirectedSSSP.NativeReportIndex
