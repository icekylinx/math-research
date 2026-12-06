import NativeMemoryPassiveSelection

/-! One real exterior write releases an entire selected raw-prefix program
in every opened copied root. The archived banks enforce the first-writer
condition, and each true internal predecessor passes the actual tagged cut. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryPassiveClosure
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryProgram (program)
open NativeCopiedBoundary (label)
open NativeCopiedAdmission (Seen jobs native)
open NativeCopiedReceipts (compiled)
open NativePhysicalCalendar (Sample)
open NativeRootForest (Executed)
open NativePassiveReceipts (Program admits)
open NativeCopiedFirstWriters (Payment Ports)
open OrderedCuts (Hierarchy)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "L" => program q p D δ ε slot
local notation "G" => geometry q p

theorem completed (dp : 0≤δ) (dc : δ≤1/786432) (ec : ε≤1/65536) (gap : 12*δ≤ε)
    (guard : 1≤p.guard) (shape : ∀i,Hierarchy (D.trees i))
    {a : Handle q D} (x : Seen L a) (t : Handle q D) (listed : t∈(compiled L).tickets)
    (written : DirectReceipts.Written (compiled L) x.record t .receipt (label q t.site)) (payment : Payment x t) :
    let selected := NativeMemoryPassiveSelection.closure q p D δ ε slot t listed
    ∀ r∈(native L).opened, ∀o∈r.samples,selected.Complete r.job.location o := by
  classical
  intro selected
  let layout := L
  have ports := NativeMemoryProgram.ports q p D δ ε slot
  have ordered := NativeMemoryProgram.ordered q p D δ ε slot
  let initial := GraphForest.initial (A:=Handle q D) layout.source
  have paid (record : Executed (Handle q D) (Handle q D)) (actual : record∈(native layout).opened)
      (sample : Sample _ _ record.job.tree) (read : sample∈record.samples) : selected.Paid record.job.location sample := by
    refine ⟨?_,fun edge => NativeMemoryPassiveSelection.predecessor q p D δ ε slot dp dc ec gap guard shape record actual sample read edge⟩
    intro u seed entered _
    change u=t at seed
    subst u
    have member := (NativeRootForest.entered (compiled layout) layout.seeds (jobs layout) initial record actual).1
    have home := ports.home record.job member t
    have allowed : layout.placement.root t ≤ record.job.id := by
      unfold admits ClosedPhysicalRoot.gate at entered
      rcases of_decide_eq_true entered with before | ⟨same,_⟩
      · exact home ▸ before.le
      · exact home ▸ same.le
    have cross (older : x.root.job.id < record.job.id) : RawRetirement.Covers (sample.before.bank.raw t) (label q t.site) :=
      NativeEntryRelease.cross_root (compiled layout) layout.seeds (jobs layout) ordered layout.source x.root record x.opened actual older
        x.sample x.archived t (label q t.site) written sample read
    cases payment with
    | prior forward => exact cross (x.home ▸ forward.trans_le allowed)
    | localEntry equal apart timed =>
      have permitted := equal ▸ allowed
      rcases lt_or_eq_of_le permitted with earlier | same
      · exact cross earlier
      · have runEq := NativeJobChronology.opened_unique (compiled layout) layout.seeds (jobs layout) ordered initial actual x.opened same.symm
        subst record
        exact NativeEntryRelease.same_root (compiled layout) layout.seeds (jobs layout) layout.source x.root x.opened x.sample sample
          x.archived read t (label q t.site) written (home.trans equal) apart timed entered
  exact (NativePassiveReceipts.forest_exact selected layout.seeds (jobs layout) initial
    (NativePassiveReceipts.initial_good (A:=Handle q D) selected layout.source rfl) ports.adjust paid).2

end UndirectedSSSP.NativeMemoryPassiveClosure
