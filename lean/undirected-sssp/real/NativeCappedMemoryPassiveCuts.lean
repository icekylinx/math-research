import NativeCappedMemoryStrictReads
import NativeMemoryPassiveSelection
import NativeMemoryFirstPayment

/-! Gate tests for physical passive tickets in an actual capped entry.
Typed sites use the final tree location, including emitted virtual rear
tickets; every forward copied passive step pays its predecessor test. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeCappedMemoryPassiveCuts
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativeMemoryRegistration (raw micro)
open NativeCappedMemoryForest (Entry)
open NativeCopiedAdmission (jobs)
open NativeCopiedBoundary (label)
open NativePassiveReceipts (admits)
open NativePhysicalCalendar (Sample)
open NativeSchedule (Positioned)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "L" => raw q p D δ ε slot
local notation "G" => geometry q p
local notation "H" => Handle q D
local notation "E" => Entry q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "point" => NativeMemoryJobs.clock q p D δ ε (micro q)
local notation "code_" => NativeMemoryPhysicalProgram.compile q p D δ ε slot

abbrev calibrated (j : J) (listed : j∈(L).jobs) := NativeCopiedCalibration.gridJob L j (NativeClockMemory.positive q p D δ ε slot j listed)

theorem member (j : J) (listed : j∈(L).jobs) :
    (calibrated q p D δ ε slot j listed).original∈jobs (NativeMemoryProgram.program q p D δ ε slot) := by
  apply List.mem_map_of_mem (f:=IndexedRootForest.Job.original)
  exact List.mem_map.mpr ⟨⟨j,listed⟩,List.mem_attach _ _,rfl⟩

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

theorem positioned (e : E) (x : Sample H H e.job.original.tree) (archived : x∈e.samples) :
    let job := NativeCappedMemoryForest.task q p D δ ε slot e.job e.listed (code_ e.job e.listed).geometry.reserve
    Positioned (job.opening e.before) (job.cap e.before) x.reading := by
  let code := code_ e.job e.listed
  have placed := NativeCappedFootprint.actual q p D δ ε slot e.job e.listed code.geometry.reserve e.before code.code
  change ∀r∈(NativeMemoryPhysicalProgram.execute q p D δ ε slot e.job e.listed code e.before).1.samples,_ at placed
  rw [←e.entered] at placed;exact placed x archived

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
    exact NativePhysicalCalendar.gate_predecessor e.job.original.location ((NativeMemoryProgram.routing q p D δ ε slot).nonnegative typed found)
      (positioned q p D δ ε slot e o archived) geo

end UndirectedSSSP.NativeCappedMemoryPassiveCuts
