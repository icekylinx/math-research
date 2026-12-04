import NativeBucketQueries

/-! The reports emitted by the one actual bucket sweep carry the native
representatives at their own boundary. Earlier observations in the same
bucket may compress paths but cannot change these representatives. -/
namespace UndirectedSSSP.NativeBucketReceipts
open NativeMergeHierarchy (State Link query)
open NativeMergeObserver (inspect run Report)
open NativeBucketQueries (Ask observation before program)
variable {n b : Nat} {I Q : Type*}

def root (s : State n I Nat) (x : Fin n) := (query s x).2.1

theorem inspect_left (s : State n I Nat) (x y : Fin n) :
    (inspect s x y).left=root s x := rfl

theorem inspect_right (s : State n I Nat) (x y : Fin n) :
    (inspect s x y).right=root s y := NativeMergeHierarchy.query_keeps s x y

theorem inspect_keeps (s : State n I Nat) (x y z : Fin n) :
    root (inspect s x y).state z=root s z := by
  unfold root
  change (query (query (query s x).1 y).1 z).2.1=(query s z).2.1
  rw [NativeMergeHierarchy.query_keeps,NativeMergeHierarchy.query_keeps]

theorem observations_keep (s : State n I Nat) (as : List (Ask n b Q)) (x : Fin n) :
    root (run s (as.map observation)).state x=root s x := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    change root (run (inspect s a.tail a.head).state (as.map observation)).state x=root s x
    rw [ih,inspect_keeps]

def representative (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (cut : Nat) (x : Fin n) :=
  root (run (NativeMergeHierarchy.initial n) (before rows qs cut)).state x

theorem same (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (cut : Nat) (x y : Fin n) :
    representative rows qs cut x=representative rows qs cut y ↔
      NativeMergeHierarchy.Class (NativeIntegerMerge.build (NativeBucketQueries.levels b) rows) (·<cut) x y := by
  have exact := NativeBucketQueries.same_cut rows qs cut x y
  dsimp only at exact
  rwa [inspect_left,inspect_right] at exact

theorem split (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (a : Ask n b Q) (present : a∈qs) :
    ∃ first : List (Ask n b Q),∃ last : List (NativeMergeObserver.Event n I Nat Q),
      program rows qs=before rows qs a.cut.val++first.map observation++observation a::last := by
  have seen : a∈(NativeBucketQueries.queriesAt qs).get a.cut := by
    rw [NativeBucketQueries.queriesAt,BusinessIndex.bucketed_at]
    exact List.mem_filter.mpr ⟨present,by simp⟩
  obtain ⟨first,rest,listed⟩ := List.mem_iff_append.mp seen
  let more := ((NativeBucketQueries.rowsAt rows).get a.cut).map
    (fun e => NativeMergeObserver.Event.link (NativeBucketQueries.inflate e)) ++
    ((List.finRange (b+1)).drop (a.cut.val+1)).flatMap (NativeBucketQueries.emit rows qs)
  refine ⟨first,rest.map observation++more,?_⟩
  have initial := List.take_append_getElem (l:=List.finRange (b+1)) (i:=a.cut.val) (by simp)
  have pointed : (List.finRange (b+1))[a.cut.val]=a.cut := by simp
  rw [pointed] at initial
  have division := List.take_append_drop (a.cut.val+1) (List.finRange (b+1))
  rw [←initial] at division
  unfold program
  rw [←division,List.flatMap_append,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [NativeBucketQueries.emit,listed,List.map_append,List.map_cons,before,more,List.append_assoc,List.cons_append]

theorem received (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (a : Ask n b Q) (present : a∈qs) :
    (⟨a.id,representative rows qs a.cut.val a.tail,representative rows qs a.cut.val a.head⟩ : Report n Q)∈
      (run (NativeMergeHierarchy.initial n) (program rows qs)).reports := by
  obtain ⟨first,last,divided⟩ := split rows qs a present
  have found := NativeMergeObserver.report_at (NativeMergeHierarchy.initial n)
    (before rows qs a.cut.val++first.map observation) last a.id a.tail a.head
  dsimp only at found
  dsimp only [observation] at divided
  rw [←divided] at found
  have left : (inspect (run (NativeMergeHierarchy.initial n)
      (before rows qs a.cut.val++first.map observation)).state a.tail a.head).left=
      representative rows qs a.cut.val a.tail := by
    rw [inspect_left,NativeMergeObserver.append]
    exact observations_keep _ first a.tail
  have right : (inspect (run (NativeMergeHierarchy.initial n)
      (before rows qs a.cut.val++first.map observation)).state a.tail a.head).right=
      representative rows qs a.cut.val a.head := by
    rw [inspect_right,NativeMergeObserver.append]
    exact observations_keep _ first a.head
  rw [left,right] at found
  exact List.mem_of_getElem? found

theorem receipt_exact (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (a : Ask n b Q) (present : a∈qs) :
    ∃ r∈(run (NativeMergeHierarchy.initial n) (program rows qs)).reports,
      r.id=a.id ∧ (r.left=r.right ↔
        NativeMergeHierarchy.Class (NativeIntegerMerge.build (NativeBucketQueries.levels b) rows) (·<a.cut.val) a.tail a.head) := by
  exact ⟨_,received rows qs a present,rfl,same rows qs a.cut.val a.tail a.head⟩

end UndirectedSSSP.NativeBucketReceipts
