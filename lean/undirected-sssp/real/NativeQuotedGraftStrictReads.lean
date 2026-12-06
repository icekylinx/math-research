import NativeQuotedRouting
import NativeQuotedSourceSeed
import NativeQuotedOrder
import NativeQuotedTiming
import NativeQuotedScalarFlow
/-! Correctness with independently prepared certified root itineraries.

 A strictly paid raw write is visible at its later capped callback.
Both the receiver snapshot and the causal delivery are taken from the
real global physical archive. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2300000
namespace UndirectedSSSP.NativeQuotedGraftStrictReads
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (raw micro)
open NativeQuotedForestEntries (Entry)
open NativeQuotedForestAgenda (run spec)
open NativeQuotedObservations (Seen)
open NativeCappedMemoryForest (task)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
open NativeOldRegistration (test)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable {q : mask.Quotient} {p : Parameters} {D : Forest q.addresses.size} {δ ε : ℝ} {slot : Fin (capacity q D)}
variable {routing : NativeQuotedRouting.Family q p D δ ε slot}
local notation "L" => raw q p D δ ε slot
local notation "H" => Handle q D
local notation "E" => Entry q p D δ ε slot routing
local notation "R" => NativeCopiedReceipts.compiled L
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "Truth" => DirectReceipts.Honest G q.source Copy.site
local notation "code_" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
local notation "point" => NativeMemoryJobs.clock q p D δ ε (micro q)

theorem retains (e : E) (valid : Truth e.before) : Truth e.after := by
  let j := NativeQuotedRootCalendar.job q p D δ ε slot (routing e.job e.listed) e.job e.listed
  let start := NativeColdPhysical.mount (NativeColdMount.slots q p D δ ε slot e.job e.listed) (j.initial e.before)
  let loc := NativeQuotedMemoryService.location q p D δ ε slot (routing e.job e.listed) e.job e.listed
  let family := NativeSoftBodyBusiness.atSite loc (NativeCopiedReceipts.compiled (L))
    (NativeSoftBodyMemory.bank q p D δ ε slot) (NativeSoftBodyMemory.owner (NativeRoles.table (NativeGroupedSolve.geometry q p)))
  let inv := fun (b : Book H H) (_ : List (NativePhysicalCalendar.Sample H H j.tree)) (_ : H→Bool) => Truth b
  have commits : NativeCappedObservedTransactions.Commits loc family inv := by
    intro site a _ cuts z st _ old fire serial
    change Truth (NativePhysicalCalendar.act loc (family site) site a cuts fire st).book
    rw [NativePhysicalCalendar.act_book]
    exact DirectReceipts.commit_honest loc.ports (family site) q.source _ _ _ _ old
  have law := NativeCappedObservedTransactions.run (NativeColdMount.slots q p D δ ε slot e.job e.listed)
    (NativeQuotedMemoryService.compile q p D δ ε slot (routing e.job e.listed) e.job e.listed).leaders loc family inv commits
    _ (NativeQuotedMemoryService.compile q p D δ ε slot (routing e.job e.listed) e.job e.listed).program ⟨none,.root (j.opening e.before) (j.cap e.before)⟩ ⟨id,id⟩
    (NativeColdProgram.fresh _ (NativeQuotedMemoryService.compile q p D δ ε slot (routing e.job e.listed) e.job e.listed).program (j.opening e.before)) start valid
  unfold Entry.after;rw [e.executed];exact law

variable {js : List (NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)}
  {start final_ : Book (Handle q D) (Handle q D)} {log : List (Entry q p D δ ε slot routing)}
theorem trace (tr : NativeCappedRootAgenda.Trace (spec q p D δ ε slot routing) (L).seeds js start log final_) (init : Truth start) : Truth final_ := by
  induction tr with
  | nil => exact init
  | skip _ _ _ ih => exact ih init
  | step e _ ih => exact ih (retains e init)

variable (q p D δ ε slot routing) (compare : DecidableLE ℝ)
local notation "O" => Seen q p D δ ε slot routing compare
local notation "result" => run q p D δ ε slot routing compare

theorem serial {a b : H} (x : O a) (y : O b) (distinct : a≠b)
    (fee : ℝ) (nn : 0≤fee) (clock : test fee (point a) (point b)=true) (gap : x.record.1.key+fee<y.record.1.key) :
    x.record.1.serial<y.record.1.serial := by
  by_cases same : (point a).tree=(point b).tree
  · have shared := NativeQuotedOrder.Seen.unique_root x y (x.home.trans (same.trans y.home.symm))
    obtain ⟨e,opened,read,used,logged,named,coord⟩ := y
    change x.root=e at shared
    subst e
    have atX := NativeColdMount.inverse q p D δ ε slot x.root.job x.root.listed x.sample.reading.address a
      (x.logged.assigned.trans (congrArg some x.handle))
    have atY := NativeColdMount.inverse q p D δ ε slot x.root.job x.root.listed read.reading.address b
      (logged.assigned.trans (congrArg some named))
    have barrier := NativeCappedMemoryScalarFlow.paid_at q p D δ ε slot x.root.job x.root.listed a b x.home.symm coord.symm fee nn clock
    rw [atX,atY] at barrier
    have diff : x.sample.reading.address≠read.reading.address := by
      intro equality
      have ha := x.logged.assigned.trans (congrArg some x.handle)
      rw [equality,logged.assigned,named] at ha
      exact distinct (Option.some.inj ha).symm
    exact NativeQuotedTiming.earlier x.root x.sample read x.archived used read.reading.address diff read.reading.event.key
      ((add_le_add_right barrier _).trans gap.le) (NativeQuotedTiming.own x.root read used)
  · have earlier : (point a).tree<(point b).tree := by simpa only [test,dite_eq_right same,decide_eq_true_eq] using clock
    exact NativeQuotedOrder.Seen.serial_of_lt x y (x.home.trans_lt (earlier.trans_eq y.home.symm))

theorem read {a b : H} (x : O a) (y : O b) (distinct : a≠b)
    (fee : ℝ) (nn : 0≤fee) (clock : test fee (point a) (point b)=true) (gap : x.record.1.key+fee<y.record.1.key)
    (t : H) (order : PhysicalBusiness.Order) (written : DirectReceipts.Written R x.record t order (NativeCopiedBoundary.label q t.site)) :
    ExteriorWrites.slot y.record.2 order t=some (NativeCopiedBoundary.label q t.site) := by
  have prices := trace (result).trace ⟨PhysicalBusiness.initial_sound _ _ _ (L).source rfl,fun _ h=>by cases h⟩
  have sound := prices.2 y.record y.logged.sample
  obtain ⟨z,stored,upper⟩ := (result).final_valid.2.thenRead x.record x.logged.sample y.record y.logged.sample
    (serial q p D δ ε slot routing compare x y distinct fee nn clock gap) _ _ _ written
  have path : OriginalOutput.OriginalWalk G q.source t.site z := by
    cases order with
    | direct => exact sound.2.1 _ _ stored
    | exterior => exact sound.2.2 _ _ stored
    | receipt => exact sound.1.1 _ _ stored
  exact le_antisymm upper ((NativeCopiedBoundary.potential q).lower path) ▸ stored

end UndirectedSSSP.NativeQuotedGraftStrictReads
