import NativePreparedQuotedRouting
import NativePreparedQuotedPayments
import NativePreparedQuotedOrder
import NativePreparedQuotedTiming

/-! A paid actual exterior write is present when its configured passive
receiver is first eligible. Coordinate separation is explicit, so the
proof also covers virtual tickets absent from the callback directory. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativePreparedQuotedFirstReceipt
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativePreparedQuotedLayout (raw)
open OrderedCuts (original)
open NativePreparedQuotedEntries (Entry)
open NativePreparedQuotedAgenda (run)
open NativePreparedQuotedObservations (Seen)
open NativeCopiedBoundary (label)
open NativePhysicalCalendar (Sample)
open NativePassiveReceipts (admits)
open NativeOldRegistration (test)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (cfg : NativePreparedQuotedLayout.Configuration q p D)
variable (routing : NativePreparedQuotedRouting.Family q p D cfg) (compare : DecidableLE ℝ)
local notation "L" => raw q p D cfg
local notation "H" => Handle q D
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "R" => NativeCopiedReceipts.compiled L
local notation "point" => cfg.family.clock
local notation "result" => run q p D cfg routing compare
local notation "O" => Seen q p D cfg routing compare
local notation "E" => Entry q p D cfg routing

def Paid {a : H} (x : O a) (t : H) := original (point a)≠original (point t) ∧
  ∃fee : ℝ,0≤fee ∧ test fee (point a) (point t)=true ∧
    x.record.1.key+fee≤NativeCopiedRows.adjust T cfg.family.bottom t (label q t.site)

theorem first {a : H} (x : O a) (t : H) (written : DirectReceipts.Written R x.record t .receipt (label q t.site))
    (funded : Paid q p D cfg routing compare x t) (e : E) (included : e∈(result).opened)
    (y : Sample H H e.job.original.tree) (used : y∈e.samples) (admits_ : admits e.job.original.location y t (label q t.site)) :
    RawRetirement.Covers (y.before.bank.raw t) (label q t.site) := by
  classical
  obtain ⟨different,fee,nn,clock,budget⟩ := funded
  have effects := e.effects
  have chronology := NativePreparedQuotedOrder.ordered_roots (result).trace (NativePreparedQuotedLayout.registered_order ..) x.root e x.opened included
  have prior (early : x.root.job.original.id<e.job.original.id) : RawRetirement.Covers (y.before.bank.raw t) (label q t.site) := by
    have between := chronology.1 early
    have logged := (x.root.records.1.logged x.sample x.archived).sample
    have archived := e.segment.2.1.sample x.record (between.sample x.record logged)
    have time := ((NativePreparedQuotedOrder.serial x.root _ x.archived).2.trans_le between.next).trans_le (NativePreparedQuotedOrder.serial e _ used).1
    exact effects.reads.2.2 y used x.record archived time t _ written
  have port := NativePreparedQuotedPayments.home q p D cfg e.job e.listed t
  have openGate := of_decide_eq_true admits_
  change e.job.original.location.ports.ticketRoot t<e.job.original.id ∨
    (e.job.original.location.ports.ticketRoot t=e.job.original.id ∧ _) at openGate
  rw [port] at openGate
  by_cases same : (point a).tree=(point t).tree
  · rcases openGate with ahead|⟨atT,admitted⟩
    · exact prior (x.home.trans_lt (same.trans_lt ahead))
    · have equal := chronology.2 (x.home.trans (same.trans atT))
      subst e
      have orig := NativePreparedQuotedLayout.inverse q p D cfg x.root.job x.root.listed x.sample.reading.address a
        (x.logged.assigned.trans (congrArg some x.handle))
      have apart := NativePreparedQuotedPayments.apart q p D cfg x.root.job x.root.listed a t x.home.symm atT different
      have gap := NativePreparedQuotedCoordinates.paid_at q p D cfg x.root.job x.root.listed a t x.home.symm atT fee nn clock
      rw [orig] at apart gap
      let price := NativeCopiedRows.adjust T cfg.family.bottom t (label q t.site)
      have due : (y.reading.cut (x.root.job.original.location.address t)).Admits price := by
        change (y.reading.cut (x.root.job.original.location.address (x.root.job.original.location.ports.ticket t))).Admits
          (x.root.job.original.location.ports.adjust t (label q t.site)) at admitted
        rwa [NativePreparedQuotedPayments.ticket q p D cfg x.root.job x.root.listed,
          NativePreparedQuotedPayments.price q p D cfg x.root.job x.root.listed] at admitted
      have ordered := NativePreparedQuotedTiming.earlier x.root x.sample y x.archived used (x.root.job.original.location.address t) apart price ((add_le_add_right gap _).trans budget) due
      exact effects.reads.2.2 y used x.record (x.root.records.1.logged x.sample x.archived).sample ordered t _ written
  · have forward : (point a).tree<(point t).tree := by simpa only [test,dite_eq_right same,decide_eq_true_eq] using clock
    exact prior (x.home.trans_lt (forward.trans_le (openGate.elim (·.le) fun h=>h.1.le)))

end UndirectedSSSP.NativePreparedQuotedFirstReceipt
