import NativeJobChronology

/-! Every actual role observation has its physical lower baseline.
Together with an upper bound on a writer and a strict paid barrier,
this proves same-root precedence for exact raw receipt reads. -/

noncomputable section

namespace UndirectedSSSP.NativeSeenPrices

open scoped NNReal
open NativeRoles (Address Role)
open NativeSelectedPaths (Context Seen graph hard initial)
open NativeRootForest (Job Executed)
open NativePhysicalCalendar (Sample)
open ProxyCalendar.ObservedForest (Nonnegative barrier)
open OriginalOutput (IsDistance Incident)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {geometry : HardeningPipeline.Geometry es p}

/-- The administrative force of each supplied job respects the
compiled physical role baseline. -/
def Calibrated (C : Context geometry) (dist : Fin n → ℝ≥0)
    (metric : ∀ v, IsDistance (graph es) s v (dist v)) : Prop :=
  ∀ job ∈ C.jobs, job.Calibrated (NativeRoles.baselines geometry dist metric) (graph es) s Address.site

theorem lower (C : Context geometry) (dist : Fin n → ℝ≥0) (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (force : Calibrated C dist metric) {a : Address n} (seen : Seen C a) :
    (NativeRoles.baselines geometry dist metric).baseline a.index.val ≤ seen.record.1.key := by
  let prices := NativeRoles.baselines geometry dist metric
  have registered (job : Job (Address n) (Address n)) (known : job∈C.jobs) :
      NativePrices.Registered job.location.ports C.rows := by
    obtain ⟨bottom,ports⟩ := C.ports job known
    rw [ports]
    exact NativeRoles.compile_registered geometry C.factor C.placed C.ready job.id bottom
  have start : NativePrices.BookOK prices (graph es) s Address.site (initial (s := s)) :=
    ⟨⟨PhysicalBusiness.initial_sound _ _ _ _ rfl,fun _ empty => by contradiction⟩,fun _ empty => by contradiction⟩
  have all := NativeRootForest.run_priced C.rows prices metric
    (NativeRoles.compile_typed geometry C.factor C.placed C.ready dist metric)
    C.seeds C.jobs registered force (initial (s := s)) start
  have bound := all.1.2 _ seen.logged.event
  change prices.baseline seen.record.1.address ≤ seen.record.1.key at bound
  rw [seen.address] at bound
  exact bound

/-- Transport a typed observation to the shared record of its root. -/
def inJob {C : Context geometry} {a : Address n} (seen : Seen C a)
    (r : Executed (Address n) (Address n)) (same : seen.rootRun = r) :
    Sample (Address n) (Address n) r.job.tree :=
  same ▸ seen.sample

theorem inJob_mem {C : Context geometry} {a : Address n} (seen : Seen C a)
    (r : Executed (Address n) (Address n)) (same : seen.rootRun = r) : inJob seen r same ∈ r.samples := by
  cases same
  exact seen.archived

theorem inJob_event {C : Context geometry} {a : Address n} (seen : Seen C a)
    (r : Executed (Address n) (Address n)) (same : seen.rootRun = r) :
    (inJob seen r same).reading.event = seen.record.1 := by
  cases same
  rfl

theorem shared_job {C : Context geometry} {a b : Address n} (writer : Seen C a) (receiver : Seen C b)
    (same : C.placed.root b = C.placed.root a) : receiver.rootRun = writer.rootRun :=
  NativeJobChronology.opened_unique C.rows C.seeds C.jobs C.ordered (initial (s := s))
    receiver.opened writer.opened (by rwa [receiver.home,writer.home])

/-- The receiver cannot already have fired when the true writer's key
and barrier lie strictly below the receiver's lower baseline. -/
theorem writer_precedes (C : Context geometry) (dist : Fin n → ℝ≥0)
    (metric : ∀ v, IsDistance (graph es) s v (dist v)) (force : Calibrated C dist metric)
    {a b : Address n} (writer : Seen C a) (receiver : Seen C b)
    (same : C.placed.root b = C.placed.root a) (nonnegative : Nonnegative writer.rootRun.job.tree)
    (strict : writer.record.1.key +
        barrier writer.sample.reading.address (inJob receiver writer.rootRun (shared_job writer receiver same)).reading.address <
      (NativeRoles.baselines geometry dist metric).baseline b.index.val) :
    writer.record.1.serial < receiver.record.1.serial := by
  let observed := inJob receiver writer.rootRun (shared_job writer receiver same)
  have keyed : writer.sample.reading.event.key +
      barrier writer.sample.reading.address observed.reading.address < observed.reading.event.key := by
    rw [inJob_event]
    exact strict.trans_le (lower C dist metric force receiver)
  have real := NativeJobChronology.earlier_of_barrier C.rows C.seeds C.jobs (initial (s := s))
    writer.rootRun writer.opened nonnegative writer.archived
    (inJob_mem receiver writer.rootRun (shared_job writer receiver same)) keyed
  rw [inJob_event] at real
  exact real

end UndirectedSSSP.NativeSeenPrices
