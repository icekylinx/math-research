import NativeQuotedRouting
import NativeQuotedPayments
import NativeQuotedPassiveRun
import NativeCappedPassiveRun
import NativeCappedMemoryPassiveCuts

/-! Correctness with independently prepared certified root itineraries.

 A single actual exterior write funds passive retirement along
every protected paid row of the selected body. Both first-entry timing
and chronological reads refer to the capped forest's own archive. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeQuotedCompleted
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativeMemoryRegistration (raw micro)
open NativeQuotedForestEntries (Entry)
open NativeQuotedForestAgenda (run)
open NativeQuotedObservations (Seen)
open NativeCopiedBoundary (label)
open NativePhysicalCalendar (Sample)
open NativePassiveReceipts (admits)
open NativeOldRegistration (test)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
variable (routing : NativeQuotedRouting.Family q p D δ ε slot) (compare : DecidableLE ℝ)
local notation "L" => raw q p D δ ε slot
local notation "H" => Handle q D
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "R" => NativeCopiedReceipts.compiled L
local notation "point" => NativeMemoryJobs.clock q p D δ ε (micro q)
local notation "result" => run q p D δ ε slot routing compare
local notation "O" => Seen q p D δ ε slot routing compare
local notation "E" => Entry q p D δ ε slot routing

def Paid {a : H} (x : O a) (t : H) := a∈roster q p D ∧ t∈roster q p D ∧ a≠t ∧
  ∃fee : ℝ,0≤fee ∧ test fee (point a) (point t)=true ∧
    x.record.1.key+fee≤NativeCopiedRows.adjust T (NativeMemoryCopies.bottom M) t (label q t.site)

theorem first {a : H} (x : O a) (t : H) (written : DirectReceipts.Written R x.record t .receipt (label q t.site))
    (funded : Paid q p D δ ε slot routing compare x t) (e : E) (included : e∈(result).opened)
    (y : Sample H H e.job.original.tree) (used : y∈e.samples) (admits_ : admits e.job.original.location y t (label q t.site)) :
    RawRetirement.Covers (y.before.bank.raw t) (label q t.site) := by
  classical
  obtain ⟨listed,target,different,fee,nn,clock,budget⟩ := funded
  have effects := e.effects
  have chronology := NativeQuotedOrder.ordered_roots (result).trace (NativeCappedMemoryForest.registered_order ..) x.root e x.opened included
  have prior (early : x.root.job.original.id<e.job.original.id) : RawRetirement.Covers (y.before.bank.raw t) (label q t.site) := by
    have between := chronology.1 early
    have logged := (x.root.records.1.logged x.sample x.archived).sample
    have archived := e.segment.2.1.sample x.record (between.sample x.record logged)
    have time := ((NativeQuotedOrder.serial x.root _ x.archived).2.trans_le between.next).trans_le (NativeQuotedOrder.serial e _ used).1
    exact effects.reads.2.2 y used x.record archived time t _ written
  have port := NativeQuotedPayments.home q p D δ ε slot routing e t
  have openGate := of_decide_eq_true admits_
  change e.job.original.location.ports.ticketRoot t<e.job.original.id ∨
    (e.job.original.location.ports.ticketRoot t=e.job.original.id ∧ _) at openGate
  rw [port] at openGate
  by_cases same : (point a).tree=(point t).tree
  · rcases openGate with ahead|⟨atT,admitted⟩
    · exact prior (x.home.trans_lt (same.trans_lt ahead))
    · have equal := chronology.2 (x.home.trans (same.trans atT))
      subst e
      have orig := NativeColdMount.inverse q p D δ ε slot x.root.job x.root.listed x.sample.reading.address a
        (x.logged.assigned.trans (congrArg some x.handle))
      have apart := NativeQuotedPayments.apart q p D δ ε slot routing x.root a t listed target x.home.symm atT different
      have gap := NativeCappedMemoryScalarFlow.paid_at q p D δ ε slot x.root.job x.root.listed a t x.home.symm atT fee nn clock
      rw [orig] at apart gap
      let price := NativeCopiedRows.adjust T (NativeMemoryCopies.bottom M) t (label q t.site)
      have due : (y.reading.cut (x.root.job.original.location.address t)).Admits price := by
        change (y.reading.cut (x.root.job.original.location.address (x.root.job.original.location.ports.ticket t))).Admits
          (x.root.job.original.location.ports.adjust t (label q t.site)) at admitted
        rwa [NativeQuotedPayments.ticket,NativeQuotedPayments.price] at admitted
      have ordered := NativeQuotedTiming.earlier x.root x.sample y x.archived used (x.root.job.original.location.address t) apart price ((add_le_add_right gap _).trans budget) due
      exact effects.reads.2.2 y used x.record (x.root.records.1.logged x.sample x.archived).sample ordered t _ written
  · have forward : (point a).tree<(point t).tree := by simpa only [test,dite_eq_right same,decide_eq_true_eq] using clock
    exact prior (x.home.trans_lt (forward.trans_le (openGate.elim (·.le) fun h=>h.1.le)))

theorem completed (dp : 0≤δ) (dc : δ≤1/786432) (ec : ε≤1/65536) (gap : 12*δ≤ε)
    (guard : 1≤p.guard) (shape : ∀i,OrderedCuts.Hierarchy (D.trees i)) {a : H} (x : O a) (t : H)
    (declared : t∈(R).tickets) (written : DirectReceipts.Written R x.record t .receipt (label q t.site))
    (funded : Paid q p D δ ε slot routing compare x t) (body : Fin (G).bodyCount) (belongs : (G).owner.get t.site=some body) :
    let selected := NativeMemoryPassiveSelection.closure q p D δ ε slot t declared
    ∀e∈(result).opened,∀y∈e.samples,(G).owner.get y.handle.site=some body → selected.Complete e.job.original.location y := by
  intro selected
  apply (NativeQuotedPassiveRun.forest selected body (NativeQuotedPassiveRun.local_seed t declared body belongs) (result).trace (NativePassiveReceipts.initial_good (A:=H) selected (L).source rfl) ?_).2
  intro e opened y used observer
  refine ⟨?_,fun edge => NativeQuotedPayments.predecessor q p D δ ε slot routing dp dc ec gap guard shape e y used edge⟩
  intro v seed paid _
  change v=t at seed;subst v
  exact first q p D δ ε slot routing compare x t written funded e opened y used paid

end UndirectedSSSP.NativeQuotedCompleted
