import NativeMergeCaptures

/-! Every queried strict child is the actual immutable tree pointer held
by the merge state at that boundary. Extra queries in a bucket preserve
both these pointers and their integer representative addresses. -/
namespace UndirectedSSSP.NativeCapturedQueries
open NativeMergeHierarchy (State Tree Link)
open NativeMergeObserver (inspect)
open NativeMergeCaptures (pack Receipt)
open NativeBucketQueries (Ask observation before program)
variable {n b : Nat} {I Q : Type*}

theorem observations_trees (s : State n I Nat) (as : List (Ask n b Q)) :
    (NativeMergeObserver.run s (as.map observation)).state.trees=s.trees := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    change (NativeMergeObserver.run (inspect s a.tail a.head).state (as.map observation)).state.trees=s.trees
    rw [ih,NativeMergeObserver.inspect_trees]

theorem pack_after (s : State n I Nat) (as : List (Ask n b Q)) (id : Q) (x y : Fin n) :
    let next := (NativeMergeObserver.run s (as.map observation)).state
    pack next (inspect next x y) id=pack s (inspect s x y) id := by
  dsimp only
  unfold pack
  rw [NativeBucketReceipts.inspect_left,NativeBucketReceipts.inspect_right,
    NativeBucketReceipts.inspect_left,NativeBucketReceipts.inspect_right]
  rw [NativeBucketReceipts.observations_keep,NativeBucketReceipts.observations_keep,observations_trees]

def state (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (cut : Nat) :=
  (NativeMergeObserver.run (NativeMergeHierarchy.initial n) (before rows qs cut)).state

def answer (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (a : Ask n b Q) :=
  let s := state rows qs a.cut.val
  pack s (inspect s a.tail a.head) a.id

theorem received (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (a : Ask n b Q) (present : a∈qs) :
    answer rows qs a∈(NativeMergeCaptures.run (NativeMergeHierarchy.initial n) (program rows qs)).receipts := by
  obtain ⟨first,last,divided⟩ := NativeBucketReceipts.split rows qs a present
  have found := NativeMergeCaptures.receipt_at (NativeMergeHierarchy.initial n)
    (before rows qs a.cut.val++first.map observation) last a.id a.tail a.head
  dsimp only at found
  dsimp only [observation] at divided
  rw [←divided] at found
  have current := congrArg NativeMergeObserver.Result.state
    (NativeMergeCaptures.simulation (NativeMergeHierarchy.initial n) (before rows qs a.cut.val++first.map observation))
  change (NativeMergeCaptures.run (NativeMergeHierarchy.initial n) (before rows qs a.cut.val++first.map observation)).state=
    (NativeMergeObserver.run (NativeMergeHierarchy.initial n) (before rows qs a.cut.val++first.map observation)).state at current
  have expected : pack (NativeMergeCaptures.run (NativeMergeHierarchy.initial n)
      (before rows qs a.cut.val++first.map observation)).state
      (inspect (NativeMergeCaptures.run (NativeMergeHierarchy.initial n)
        (before rows qs a.cut.val++first.map observation)).state a.tail a.head) a.id=answer rows qs a := by
    rw [current,NativeMergeObserver.append]
    exact pack_after _ first a.id a.tail a.head
  rw [expected] at found
  exact List.mem_of_getElem? found

theorem valid (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (cut : Nat) :
    NativeMergeHierarchy.Valid (state rows qs cut) :=
  (NativeMergeObserver.history (NativeMergeHierarchy.initial n) [] (NativeMergeHierarchy.initial_history n)
    (before rows qs cut) (NativeBucketQueries.prefix_sorted rows qs cut) (by simp)).valid

theorem owns (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (a : Ask n b Q) :
    ∃ l r,(answer rows qs a).leftTree=some l ∧ (answer rows qs a).rightTree=some r ∧
      a.tail∈l.leaves ∧ a.head∈r.leaves :=
  NativeMergeCaptures.owns _ (valid rows qs a.cut.val) a.id a.tail a.head

theorem component (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (a : Ask n b Q)
    (t : Tree n I Nat) (read : (answer rows qs a).leftTree=some t) (x : Fin n) :
    x∈t.leaves ↔ NativeMergeHierarchy.Class
      (NativeIntegerMerge.build (NativeBucketQueries.levels b) rows) (·<a.cut.val) a.tail x := by
  rw [NativeMergeCaptures.members _ (valid rows qs a.cut.val) a.id a.tail a.head x t read]
  exact NativeBucketQueries.same_cut rows qs a.cut.val a.tail x

end UndirectedSSSP.NativeCapturedQueries
