import NativeQuotedRouting
import NativeQuotedTiming
import NativeCappedMemoryPassiveCuts
import NativeQuotedOrder
import NativeMemoryPassiveSelection
import NativeMemoryFirstPayment

/-! Correctness with independently prepared certified root itineraries.

 Gate tests for physical passive tickets in an actual capped entry.
Typed sites use the final tree location, including emitted virtual rear
tickets; every forward copied passive step pays its predecessor test. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeQuotedPayments
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativeMemoryRegistration (raw micro)
open NativeQuotedForestEntries (Entry)
open NativeCappedMemoryPassiveCuts (calibrated member)
open NativeCopiedAdmission (jobs)
open NativeCopiedBoundary (label)
open NativePassiveReceipts (admits)
open NativePhysicalCalendar (Sample)
open NativeSchedule (Positioned)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
variable (routing : NativeQuotedRouting.Family q p D δ ε slot)
local notation "L" => raw q p D δ ε slot
local notation "G" => geometry q p
local notation "H" => Handle q D
local notation "E" => Entry q p D δ ε slot routing
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "point" => NativeMemoryJobs.clock q p D δ ε (micro q)
local notation "code_" => NativeMemoryPhysicalProgram.compile q p D δ ε slot

theorem ticket (e : E) (t : H) : e.job.original.location.ports.ticket t=t :=
  NativeMemorySamplePayments.raw_port q p D δ ε slot _ (member q p D δ ε slot e.job e.listed) t

theorem home (e : E) (t : H) : e.job.original.location.ports.ticketRoot t=(point t).tree :=
  (NativeMemoryProgram.ports q p D δ ε slot).home _ (member q p D δ ε slot e.job e.listed) t

theorem price (e : E) (t : H) (z : ℝ≥0) : e.job.original.location.ports.adjust t z=
    NativeCopiedRows.adjust T (NativeMemoryCopies.bottom M) t z :=
  NativeMemorySamplePayments.price q p D δ ε slot _ (member q p D δ ε slot e.job e.listed) t z

theorem apart (e : E) (a b : H) (ha : a∈roster q p D) (hb : b∈roster q p D)
    (atA : (point a).tree=e.job.original.id) (atB : (point b).tree=e.job.original.id) (different : a≠b) :
    e.job.original.location.address a≠e.job.original.location.address b :=
  fun eq => different (NativeMemoryFirstPayment.address_unique q p D δ ε slot _ (member q p D δ ε slot e.job e.listed) a b ha hb atA atB eq)

theorem predecessor (dp : 0≤δ) (dc : δ≤1/786432) (ec : ε≤1/65536) (gap : 12*δ≤ε)
    (guard : 1≤p.guard) (shape : ∀i,OrderedCuts.Hierarchy (D.trees i)) (e : E) (o : Sample H H e.job.original.tree) (archived : o∈e.samples)
    {x y : H} {w : ℝ≥0} (step : NativeMemoryPassiveSelection.Step q p D δ ε slot x w y) :
    admits e.job.original.location o y (label q y.site) → admits e.job.original.location o x (label q x.site) := by
  cases step with
  | edge r enabled =>
    obtain ⟨j,oa,ob⟩ := enabled.body
    obtain ⟨v,gen,pass,tail,head⟩ := enabled.selected
    have pay := NativeMemoryPassiveVariants.actual q p D δ ε dp dc ec gap guard shape slot r enabled.stored
      j oa ob enabled.virtualTail enabled.virtualHead v gen pass (fun _=>tail) (fun _=>head)
    let typed := (calibrated q p D δ ε slot e.job e.listed).original
    have found := member q p D δ ε slot e.job e.listed
    have geo := NativeMemorySamplePayments.predecessor q p D δ ε slot typed found r pay (label q r.tail.site)
    rw [enabled.tight] at geo
    exact NativeQuotedTiming.predecessor e o archived geo

end UndirectedSSSP.NativeQuotedPayments
