import NativeCopiedBoundary
import NativeCopiedAdmission
import NativeEntryRelease

/-! A genuine original row can seed the first retirement of any full
copied ticket. Every callback in the run is accounted for, including
callbacks before the writer whose native gate cannot yet admit that
true price. The seed may lie in another root or in the writer's root. -/

noncomputable section
namespace UndirectedSSSP.NativeCopiedFirstWriters

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCopiedSolve (Layout)
open NativeCopiedRows (Copy)
open NativeCopiedBoundary (label)
open NativeCopiedReceipts (compiled)
open NativeCopiedAdmission (Seen jobs Ordered native)
open NativeRootForest (Executed)
open NativePhysicalCalendar (Sample)
open NativePassiveReceipts (Program admits)
open ProxyCalendar.ObservedForest (barrier)

variable {n m c r : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {params : Parameters}

structure Ports (L : Layout q params c r) : Prop where
  home : ∀ j ∈ jobs L, ∀ t, j.location.ports.ticketRoot t = L.placement.root t
  adjust : ∀ j ∈ jobs L, ∀ t, Monotone (j.location.ports.adjust t)

/-- If writer and ticket have the same root, the writer's allocated
position excludes the true raw price up to its own callback. -/
inductive Payment {L : Layout q params c r} {a : Copy q.addresses.size c} (x : Seen L a)
    (t : Copy q.addresses.size c) : Prop where
  | prior (forward : L.placement.root a < L.placement.root t)
  | localEntry (home : L.placement.root t = x.root.job.id)
      (apart : x.sample.reading.address ≠ x.root.job.location.address (x.root.job.location.ports.ticket t))
      (paid : x.record.1.key + barrier x.sample.reading.address
        (x.root.job.location.address (x.root.job.location.ports.ticket t)) ≤ x.root.job.location.ports.adjust t (label q t.site))

private def single (L : Layout q params c r) (t : Copy q.addresses.size c) (listed : t ∈ (compiled L).tickets) :
    Program (compiled L) q.source where
  seed a := a = t
  leg _ _ _ := False
  truth a := label q a.site
  metric a := NativeCopiedBoundary.metric q a.site
  covered := by intro x path; cases path with | entry h => exact h ▸ listed | step _ h => exact h.elim
  installed := fun h => h.elim
  tight := fun h => h.elim

/-- The actual retirement state and pre-passive banks of every opened
root are reconstructed from the original write. No earlier-retirement
invariant is required from the caller. -/
theorem retired (L : Layout q params c r) (ordered : Ordered L) (ports : Ports L) {a : Copy q.addresses.size c}
    (x : Seen L a) (t : Copy q.addresses.size c) (listed : t ∈ (compiled L).tickets)
    (written : DirectReceipts.Written (compiled L) x.record t .receipt (label q t.site)) (payment : Payment x t)
    (run : Executed (Copy q.addresses.size c) (Copy q.addresses.size c)) (opened : run ∈ (native L).opened)
    (o : Sample (Copy q.addresses.size c) (Copy q.addresses.size c) run.job.tree) (archived : o ∈ run.samples)
    (due : admits run.job.location o t (label q t.site)) : o.snapshot.bank.done t = some (label q t.site) := by
  classical
  let p := single L t listed
  let initial := GraphForest.initial (A := Copy q.addresses.size c) L.source
  have paid (record : Executed (Copy q.addresses.size c) (Copy q.addresses.size c)) (actual : record ∈ (native L).opened)
      (sample : Sample _ _ record.job.tree) (read : sample ∈ record.samples) : p.Paid record.job.location sample := by
    refine ⟨?_,fun h => False.elim h⟩
    intro u seed entered _
    change u = t at seed
    subst u
    have member := (NativeRootForest.entered (compiled L) L.seeds (jobs L) initial record actual).1
    have home := ports.home record.job member t
    have allowed : L.placement.root t ≤ record.job.id := by
      unfold admits ClosedPhysicalRoot.gate at entered
      rcases of_decide_eq_true entered with before | ⟨same,_⟩
      · exact home ▸ before.le
      · exact home ▸ same.le
    have cross (older : x.root.job.id < record.job.id) : RawRetirement.Covers (sample.before.bank.raw t) (label q t.site) :=
      NativeEntryRelease.cross_root (compiled L) L.seeds (jobs L) ordered L.source x.root record x.opened actual older
        x.sample x.archived t (label q t.site) written sample read
    cases payment with
    | prior forward => exact cross (x.home ▸ forward.trans_le allowed)
    | localEntry equal apart timed =>
      have permitted := equal ▸ allowed
      rcases lt_or_eq_of_le permitted with earlier | same
      · exact cross earlier
      · have runEq := NativeJobChronology.opened_unique (compiled L) L.seeds (jobs L) ordered initial actual x.opened same.symm
        subst record
        exact NativeEntryRelease.same_root (compiled L) L.seeds (jobs L) L.source x.root x.opened x.sample sample
          x.archived read t (label q t.site) written (home.trans equal) apart timed entered
  have closed := (NativePassiveReceipts.forest_exact p L.seeds (jobs L) initial
    (NativePassiveReceipts.initial_good (A := Copy q.addresses.size c) p L.source rfl) ports.adjust paid).2
  exact (closed run opened o archived).2 t (.entry rfl) due

end UndirectedSSSP.NativeCopiedFirstWriters
