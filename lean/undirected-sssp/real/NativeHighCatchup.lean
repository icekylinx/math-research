import NativeReadyActivation

/-! The actual passive closure bounds an unready receipt's observer
key. A local two-barrier bound then pays the next J when the current
first-group callback cannot reuse that receipt. -/

noncomputable section

namespace UndirectedSSSP.NativeHighCatchup

open scoped NNReal
open NativeCuts (Clock)
open NativeRoles (Address)
open NativeSelectedPaths (Context Seen graph hard initial)
open NativeReadyActivation (J receipt SameContainer Served)
open NativePassiveReceipts (Program)
open OriginalOutput (IsDistance)
open RawRetirement (Protected)
open ProxyCalendar.ObservedForest (Nonnegative barrier)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {geometry : HardeningPipeline.Geometry es p}

/-- Apply the exact protection result at the actual callback whenever
the typed geometry admits the ticket. -/
theorem read_admitted (C : Context geometry) {a : Address n} (observer : Seen C a)
    (program : Program C.rows s)
    (paid : ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, program.Paid r.job.location o)
    (ticket : Address n) (path : Protected program.seed program.leg ticket)
    (due : let loc := observer.rootRun.job.location
      loc.ports.ticketRoot ticket < loc.ports.root ∨
        (loc.ports.ticketRoot ticket = loc.ports.root ∧
          loc.ports.adjust ticket (program.truth ticket) +
            barrier (loc.address (loc.ports.ticket ticket)) observer.sample.reading.address ≤ observer.record.1.key)) :
    observer.record.2.bank.done ticket = some (program.truth ticket) := by
  let r := observer.rootRun
  let plan := NativePhysicalCalendar.compile r.job.location C.rows (r.job.layout r.before)
    (r.job.opening r.before) (r.job.cap r.before) (r.job.window_bounds r.before)
  have actual := NativeEntryRelease.executed_result C.rows C.seeds C.jobs (initial (s := s)) r observer.opened
  have reading := NativeEntryRelease.reading_archived C.rows C.seeds C.jobs (initial (s := s))
    r observer.opened observer.sample observer.archived
  change observer.sample.reading ∈ r.result.2 at reading
  rw [actual] at reading
  have position := NativeSchedule.positioned plan r.before.next (r.job.initial r.before) observer.sample.reading reading
  have adjust (job : NativeRootForest.Job (Address n) (Address n)) (found : job ∈ C.jobs) :
      ∀ x, Monotone (job.location.ports.adjust x) := by
    obtain ⟨bottom,ports⟩ := C.ports job found
    rw [ports]
    exact fun x => NativeRoles.adjusted_mono (NativeRoles.table geometry) bottom x
  have history := NativePassiveReceipts.forest_exact program C.seeds C.jobs (initial (s := s))
    (NativePassiveReceipts.initial_good program (hard s) rfl) adjust paid
  exact (history.2 r observer.opened observer.sample observer.archived).2 ticket path
    (NativePhysicalCalendar.gate_deadline r.job.location position due)

/-- An unretired protected ticket which is already in scope must share
the observer's root, and the actual observer key is below the paid
threshold for admission at its current typed cut. -/
theorem unready_threshold (C : Context geometry) {a : Address n} (observer : Seen C a)
    (program : Program C.rows s)
    (paid : ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, program.Paid r.job.location o)
    (ticket : Address n) (path : Protected program.seed program.leg ticket)
    (inScope : observer.rootRun.job.location.ports.ticketRoot ticket ≤ observer.rootRun.job.id)
    (empty : observer.record.2.bank.done ticket = none) :
    let loc := observer.rootRun.job.location
    loc.ports.ticketRoot ticket = loc.ports.root ∧
      observer.record.1.key < loc.ports.adjust ticket (program.truth ticket) +
        barrier (loc.address (loc.ports.ticket ticket)) observer.sample.reading.address := by
  have notEarlier : ¬ observer.rootRun.job.location.ports.ticketRoot ticket < observer.rootRun.job.id := by
    intro before
    have received := read_admitted C observer program paid ticket path (Or.inl before)
    rw [empty] at received
    contradiction
  have same := le_antisymm inScope (Nat.le_of_not_gt notEarlier)
  refine ⟨same,?_⟩
  apply lt_of_not_ge
  intro due
  have received := read_admitted C observer program paid ticket path (.inr ⟨same,due⟩)
  rw [empty] at received
  contradiction

/-- In the unready same-container case, a static bound for the backward
admission barrier followed by the forward active barrier gives the
ideal current J payment. The proof does not assume a new J has fired. -/
theorem catchup_placement (C : Context geometry) {dist : Fin n → ℝ≥0} {limit : Fin n → ℝ}
    {x y : Fin n} (current : Served C dist limit x) (program : Program C.rows s)
    (paid : ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, program.Paid r.job.location o)
    (path : Protected program.seed program.leg (receipt y))
    (passiveHome : current.event.rootRun.job.location.ports.ticketRoot (receipt y) ≤ current.event.rootRun.job.id)
    (empty : current.event.record.2.bank.done (receipt y) = none)
    (compatible : SameContainer C current.observer y) (different : current.observer ≠ y)
    (nonnegative : Nonnegative current.event.rootRun.job.tree)
    (allocated : ∀ site, current.event.rootRun.job.location.handle site = some (J y) →
      current.event.rootRun.job.location.address (J y) = site)
    (static : let loc := current.event.rootRun.job.location
      loc.ports.adjust (receipt y) (program.truth (receipt y)) +
        barrier (loc.address (loc.ports.ticket (receipt y))) current.event.sample.reading.address +
        barrier current.event.sample.reading.address (loc.address (J y)) ≤ limit y) :
    NativeActivePropagation.ClockPlacement C current.event (J y) (limit y) := by
  have key := (unready_threshold C current.event program paid (receipt y) path passiveHome empty).2
  have between : J current.observer ≠ J y := fun equal => different (congrArg Address.site equal)
  exact .shared compatible.1.symm nonnegative between allocated
    ((add_lt_add_left key _).le.trans static)

/-- Choose the reusable or catch-up branch by the actual passive bank
of the current observation. Both branches obey the next site's charged
deadline, and the reuse branch needs no new clock. -/
theorem same_container_step (C : Context geometry) {dist : Fin n → ℝ≥0}
    {metric : ∀ v, IsDistance (graph es) s v (dist v)} {limit : Fin n → ℝ} {x y : Fin n}
    (current : Served C dist limit x) (program : Program C.rows s)
    (paid : ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, program.Paid r.job.location o)
    (path : Protected program.seed program.leg (receipt y))
    (passiveHome : current.event.rootRun.job.location.ports.ticketRoot (receipt y) ≤ current.event.rootRun.job.id)
    (compatible : SameContainer C current.observer y) (different : current.observer ≠ y)
    (advance : limit x ≤ limit y) (nonnegative : Nonnegative current.event.rootRun.job.tree)
    (allocated : ∀ site, current.event.rootRun.job.location.handle site = some (J y) →
      current.event.rootRun.job.location.address (J y) = site)
    (static : let loc := current.event.rootRun.job.location
      loc.ports.adjust (receipt y) (program.truth (receipt y)) +
        barrier (loc.address (loc.ports.ticket (receipt y))) current.event.sample.reading.address +
        barrier current.event.sample.reading.address (loc.address (J y)) ≤ limit y)
    (send : NativeReadyActivation.ReadySend C dist x (J y))
    (matching : ReadyItems.Matching send.item current.event.record.1)
    (handles : ∀ o ∈ current.event.rootRun.samples, current.event.rootRun.job.id = C.placed.root o.handle)
    (price : send.price ≤ limit y) (cover : NativeSelectedPaths.CoversSite C (J y))
    (due : ∀ seen : Seen C (J y), let loc := seen.rootRun.job.location
      loc.ports.ticketRoot (receipt y) < loc.ports.root ∨
        (loc.ports.ticketRoot (receipt y) = loc.ports.root ∧
          loc.ports.adjust (receipt y) (program.truth (receipt y)) +
            barrier (loc.address (loc.ports.ticket (receipt y))) seen.sample.reading.address ≤
          (NativeRoles.baselines geometry dist metric).baseline (J y).index.val)) :
    NativeReadyActivation.Advancement (metric := metric) program send current := by
  cases has : current.event.record.2.bank.done (receipt y) with
  | none =>
    have next := catchup_placement C current program paid path passiveHome has compatible different nonnegative allocated static
    exact .transmit matching next handles price cover due
  | some d => exact .reuse compatible (current.key.trans advance) ⟨d,has⟩

/-- The cached envelope bounds and the two small same-container
movements pay the unready branch at the literal sentinel phase. The
passive admission price uses the actual job's inherited memory bottom. -/
theorem unready_sentinel_phase (C : Context geometry) {dist : Fin n → ℝ≥0} {limit : Fin n → ℝ}
    {x y : Fin n} (current : Served C dist limit x) (program : Program C.rows s)
    (paid : ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, program.Paid r.job.location o)
    (path : Protected program.seed program.leg (receipt y))
    (passiveHome : current.event.rootRun.job.location.ports.ticketRoot (receipt y) ≤ current.event.rootRun.job.id)
    (empty : current.event.record.2.bank.done (receipt y) = none)
    (positive : 0 < ((NativeRoles.table geometry).get y).radius)
    (envelope : ((NativeRoles.table geometry).get y).envelope.a.eval ≤ ((NativeRoles.table geometry).get y).envelope.beta)
    (small : ((NativeRoles.table geometry).get y).envelope.beta ≤
      2 * (((NativeRoles.table geometry).get y).radius : ℝ) / 1048576)
    (large : ((NativeRoles.table geometry).get y).envelope.b.eval ≤
      16 * (((NativeRoles.table geometry).get y).radius : ℝ) / 1048576)
    (moves : let loc := current.event.rootRun.job.location
      barrier (loc.address (loc.ports.ticket (receipt y))) current.event.sample.reading.address +
        barrier current.event.sample.reading.address (loc.address (J y)) ≤
          4 * (((NativeRoles.table geometry).get y).radius : ℝ) / 65536) :
    current.event.record.1.key + barrier current.event.sample.reading.address
      (current.event.rootRun.job.location.address (J y)) <
        (program.truth (receipt y) : ℝ) + (NativeRoles.phase (NativeRoles.table geometry) (J y)).offset := by
  let loc := current.event.rootRun.job.location
  let amounts := (NativeRoles.table geometry).get y
  have job := (NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) current.event.rootRun current.event.opened).1
  obtain ⟨bottom,ports⟩ := C.ports current.event.rootRun.job job
  have adjust : loc.ports.adjust (receipt y) (program.truth (receipt y)) =
      PhysicalPrices.passive (program.truth (receipt y)) amounts.radius amounts.envelope.a.eval (bottom (receipt y)) := by
    change current.event.rootRun.job.location.ports.adjust (receipt y) (program.truth (receipt y)) = _
    rw [ports]
    rfl
  have passive := (unready_threshold C current.event program paid (receipt y) path passiveHome empty).2
  change current.event.record.1.key < loc.ports.adjust (receipt y) (program.truth (receipt y)) + _ at passive
  rw [adjust] at passive
  have bounded := PhysicalPrices.same_container (by exact_mod_cast positive) envelope small large moves passive
  change current.event.record.1.key + _ <
    (program.truth (receipt y) : ℝ) + ((amounts.radius : ℝ)-amounts.envelope.b.eval)
  exact bounded.trans_le (by linarith)

end UndirectedSSSP.NativeHighCatchup
