import NativePreparedQuotedFirstReceipt
import NativePreparedQuotedPassiveRun

/-! Complete the selected body's physical passive paths in the same
configured agenda. Each selected predecessor is paid at its actual clock
and adjustment; the seed uses the archived first-eligible write. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativePreparedQuotedCompleted
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativePreparedQuotedLayout (raw)
open NativePreparedQuotedEntries (Entry)
open NativePreparedQuotedAgenda (run)
open NativePreparedQuotedObservations (Seen)
open NativeCopiedBoundary (label)
open NativePhysicalCalendar (Sample)
open NativePassiveReceipts (admits)
open NativeOldRegistration (test)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (cfg : NativePreparedQuotedLayout.Configuration q p D)
local notation "L" => raw q p D cfg
local notation "H" => Handle q D
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "R" => NativeCopiedReceipts.compiled L
local notation "point" => cfg.family.clock

def Paid (a b : H) : Prop :=
  ∃fee : ℝ,0≤fee ∧ test fee (point a) (point b)=true ∧
    NativeCopiedRows.adjust T cfg.family.bottom a (label q a.site)+fee≤
      NativeCopiedRows.adjust T cfg.family.bottom b (label q b.site)

variable (routing : NativePreparedQuotedRouting.Family q p D cfg) (compare : DecidableLE ℝ)
local notation "result" => run q p D cfg routing compare
local notation "O" => Seen q p D cfg routing compare
local notation "E" => Entry q p D cfg routing

theorem predecessor (e : E) (y : Sample H H e.job.original.tree) (used : y∈e.samples)
    (a b : H) (funded : Paid q p D cfg a b) :
    admits e.job.original.location y b (label q b.site) →
      admits e.job.original.location y a (label q a.site) := by
  obtain ⟨fee,nonnegative,clock,price⟩ := funded
  have paid := NativePreparedQuotedPayments.predecessor q p D cfg e.job e.listed a b
    (label q a.site) (label q b.site) fee nonnegative clock price
  exact NativePreparedQuotedTiming.predecessor e y used paid

theorem completed {a : H} (x : O a) (t : H) (declared : t∈(R).tickets)
    (written : DirectReceipts.Written R x.record t .receipt (label q t.site))
    (funded : NativePreparedQuotedFirstReceipt.Paid q p D cfg routing compare x t)
    (body : Fin (G).bodyCount) (belongs : (G).owner.get t.site=some body)
    (payments : ∀{u v : H} {w : ℝ≥0},NativePreparedQuotedSelection.Step q p D cfg u w v →
      Paid q p D cfg u v) :
    let selected := NativePreparedQuotedSelection.closure q p D cfg t declared
    ∀e∈(result).opened,∀y∈e.samples,(G).owner.get y.handle.site=some body →
      selected.Complete e.job.original.location y := by
  intro selected
  apply (NativePreparedQuotedPassiveRun.forest selected body
    (NativePreparedQuotedPassiveRun.local_seed t declared body belongs)
    (result).trace (NativePassiveReceipts.initial_good (A:=H) selected (L).source rfl) ?_).2
  intro e opened y used observer
  refine ⟨?_,fun edge => predecessor q p D cfg routing e y used _ _ (payments edge)⟩
  intro v seed paid _
  change v=t at seed
  subst v
  exact NativePreparedQuotedFirstReceipt.first q p D cfg routing compare x t written funded e opened y used paid

end UndirectedSSSP.NativePreparedQuotedCompleted
