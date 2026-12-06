import NativePreparedQuotedPopulation

/-! Root activation, archive-prefix updates and chronological callback
ticks for the configured interpreter. The scalar-offer population is
retained as an explicit term; no output-state cost substitution is made. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativePreparedQuotedRunCounts
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativePreparedQuotedEntries (Entry)
open ClosedPhysicalRoot (Book)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (cfg : NativePreparedQuotedLayout.Configuration q p D)
  (routing : NativePreparedQuotedRouting.Family q p D cfg)
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg
local notation "H" => Handle q D
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "E" => Entry q p D cfg routing
local notation "spec_" => NativePreparedQuotedAgenda.spec q p D cfg routing
local notation "handles" => NativePreparedQuotedPopulation.handles q p D cfg routing

theorem jobs : (L).jobs.length≤D.count := by
  change ((List.finRange D.count).filterMap _).length≤D.count
  exact (List.length_filterMap_le ..).trans_eq List.length_finRange

theorem ticks {js : List (J)} {first last : Book H H} {opened : List (E)}
    (tr : NativeCappedRootAgenda.Trace (spec_) (L).seeds js first opened last) :
    last.next=first.next+(opened.flatMap (handles)).length := by
  induction tr with
  | nil => simp
  | skip _ _ _ ih => exact ih
  | step e _ ih =>
    have head := e.records.1.count
    change e.after.next=e.before.next+e.samples.length at head
    have size : (handles e).length=e.samples.length := List.length_map ..
    change _=e.after.next+_ at ih
    simp only [List.flatMap_cons,List.length_append]
    change _=e.before.next+((handles e).length+_)
    rw [ih,head,size,Nat.add_assoc]

variable (compare : DecidableLE ℝ)

theorem callback_ticks :
    (NativePreparedQuotedAgenda.run q p D cfg routing compare).book.next=
      (NativePreparedQuotedPopulation.observed q p D cfg routing compare).length := by
  have count := ticks q p D cfg routing (NativePreparedQuotedAgenda.run q p D cfg routing compare).trace
  simpa only [GraphForest.initial,Nat.zero_add,NativePreparedQuotedPopulation.observed] using count

theorem entered :
    (NativePreparedQuotedAgenda.run q p D cfg routing compare).opened.length≤D.count := by
  have found := (NativeCappedObserverTrace.sublist
    (NativePreparedQuotedAgenda.run q p D cfg routing compare).trace).length_le
  simpa only [List.length_map] using found.trans (jobs q p D cfg)

end UndirectedSSSP.NativePreparedQuotedRunCounts
