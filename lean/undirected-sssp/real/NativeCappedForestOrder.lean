import NativeCappedMemoryTrace

/-! The actual root agenda processes each root number at most once.
Every sample in an earlier root precedes every sample in a later
one, and the later opening book contains the earlier root's writes. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace UndirectedSSSP.NativeCappedMemoryForest
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open ClosedPhysicalRoot (Book)
open GraphActivation (Extension)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable {q : mask.Quotient} {p : Parameters} {D : Forest q.addresses.size} {δ ε : ℝ} {slot : Fin (capacity q D)}
local notation "E" => Entry q p D δ ε slot
variable {js : List (NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)}
  {start final_ : Book (Handle q D) (Handle q D)} {log : List (Entry q p D δ ε slot)}
variable (tr : Trace q p D δ ε slot js start log final_)

include tr in
theorem Trace.ordered_roots (sorted : js.Pairwise (fun x y => x.original.id<y.original.id))
    (a b : E) (ha : a∈log) (hb : b∈log) :
    (a.job.original.id<b.job.original.id → Extension a.after b.before) ∧
    (a.job.original.id=b.job.original.id → a=b) := by
  induction tr with
  | nil => contradiction
  | skip _ _ _ ih => exact ih sorted.tail ha hb
  | step e tail ih =>
    have high (v : E) (included : v∈_) : e.job.original.id<v.job.original.id :=
      (List.pairwise_cons.mp sorted).1 v.job (tail.sublist.subset (List.mem_map_of_mem (f:=fun x => x.job) included))
    rcases List.mem_cons.mp ha with rfl|inA <;> rcases List.mem_cons.mp hb with rfl|inB
    · exact ⟨fun lt => (Nat.lt_irrefl _ lt).elim,fun _ => rfl⟩
    · exact ⟨fun _ => (tail.contains b inB).1,fun eq => (Nat.ne_of_lt (high b inB) eq).elim⟩
    · have lt := high a inA
      exact ⟨fun bad => (Nat.lt_asymm lt bad).elim,fun eq => (Nat.ne_of_lt lt eq.symm).elim⟩
    · exact ih sorted.tail inA inB

variable {compare : DecidableLE ℝ} {a b : Handle q D}
theorem Seen.before_of_lt (x : Seen q p D δ ε slot compare a) (y : Seen q p D δ ε slot compare b)
    (h : x.root.job.original.id<y.root.job.original.id) : Extension x.root.after y.root.before :=
  ((run q p D δ ε slot compare).trace.ordered_roots (registered_order ..) x.root y.root x.opened y.opened).1 h

theorem Seen.unique_root (x : Seen q p D δ ε slot compare a) (y : Seen q p D δ ε slot compare b)
    (h : x.root.job.original.id=y.root.job.original.id) : x.root=y.root :=
  ((run q p D δ ε slot compare).trace.ordered_roots (registered_order ..) x.root y.root x.opened y.opened).2 h

theorem Seen.serial_of_lt (x : Seen q p D δ ε slot compare a) (y : Seen q p D δ ε slot compare b)
    (h : x.root.job.original.id<y.root.job.original.id) : x.sample.reading.event.serial<y.sample.reading.event.serial :=
  ((x.root.serial _ x.archived).2.trans_le (x.before_of_lt y h).next).trans_le (y.root.serial _ y.archived).1

end UndirectedSSSP.NativeCappedMemoryForest
