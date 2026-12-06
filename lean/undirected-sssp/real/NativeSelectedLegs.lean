import NativeEntryRelease

/-! A protected proof needs only its chosen finite chain of registered
raw dependencies. Restrict the retirement program to that chain, so
unselected tight edges do not require predecessor barrier payments. -/

noncomputable section

namespace UndirectedSSSP.NativeSelectedLegs

open scoped NNReal
open RawRetirement (Protected)
open PhysicalBusiness (GraphRows)
open NativeRoles (Address)
open NativeSelectedPaths (Context Seen entry)
open NativePassiveReceipts (Program bodyProgram)
open OriginalOutput (IsDistance)

abbrev RawLeg (T : Type*) := T × ℝ≥0 × T

private theorem protected_mono {T : Type*} {seed : T → Prop} {legs others : T → ℝ≥0 → T → Prop}
    {v : T} (path : Protected seed legs v) (keep : ∀ {x w y}, legs x w y → others x w y) :
    Protected seed others v := by
  induction path with
  | entry has => exact .entry has
  | step _ e ih => exact .step ih (keep e)

/-- Every protected witness admits a finite selection of its real
dependencies, including the final row into its chosen terminal clone. -/
theorem finite_path {T : Type*} {seed : T → Prop} {leg : T → ℝ≥0 → T → Prop}
    {v : T} (path : Protected seed leg v) :
    ∃ chosen : List (RawLeg T), (∀ x w y, (x,w,y) ∈ chosen → leg x w y) ∧
      Protected seed (fun x w y => (x,w,y) ∈ chosen) v := by
  induction path with
  | entry has => exact ⟨[],fun _ _ _ absent => False.elim (List.not_mem_nil absent),.entry has⟩
  | @step u v w _ edge ih =>
    obtain ⟨chosen,valid,shorter⟩ := ih
    refine ⟨(u,w,v)::chosen,?_,.step (protected_mono shorter (fun h => List.mem_cons_of_mem _ h)) List.mem_cons_self⟩
    intro x a y found
    rcases List.mem_cons.mp found with same | old
    · obtain ⟨rfl,rfl,rfl⟩ := by simpa only [Prod.mk.injEq] using same
      exact edge
    · exact valid _ _ _ old

variable {T V Id : Type*} {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V} {src : V}
variable {rows : GraphRows g point}

/-- Restriction does not alter the physical solver, registered rows,
truth values or native ticket enumeration. It changes which proof
parents have to meet the checked geometric bounds. -/
def restrict (p : Program rows src) (chosen : List (RawLeg T))
    (valid : ∀ x w y, (x,w,y) ∈ chosen → p.leg x w y) : Program rows src where
  seed := p.seed
  leg := fun x w y => (x,w,y) ∈ chosen
  truth := p.truth
  metric := p.metric
  covered := fun _ path => p.covered _ (protected_mono path (valid _ _ _))
  installed := fun row => p.installed (valid _ _ _ row)
  tight := fun row => p.tight (valid _ _ _ row)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {geometry : HardeningPipeline.Geometry es p}

/-- The actual chosen original-body witness therefore produces a sound
finite program for exactly the rows used to mature the selected clone. -/
theorem terminal_selection (C : Context geometry) {start v : Fin n} {body : Fin geometry.bodyCount}
    (entrySite : NativeBodyPaths.BodySite geometry body start)
    (dist : Fin n → ℝ≥0) (metric : ∀ u, IsDistance (NativeSelectedPaths.graph es) s u (dist u))
    {a b : ℝ≥0} (entryWalk : OriginalOutput.OriginalWalk (NativeSelectedPaths.graph es) s start a)
    (inside : NativeBodyPaths.BodyWalk geometry body start v b) (positive : 0 < b)
    (best : IsDistance (NativeSelectedPaths.graph es) s v (a+b))
    {clone : NativeRoles.Role} (terminal : NativeBodyPaths.IsTerminalClone clone) :
    ∃ chosen : List (RawLeg (Address n)), ∃ valid : ∀ x w y, (x,w,y) ∈ chosen → NativeBodyPaths.Leg geometry body x w y,
      let selected := restrict (bodyProgram C entrySite dist metric) chosen valid
      Protected selected.seed selected.leg ⟨v,clone⟩ := by
  obtain ⟨chosen,valid,witness⟩ :=
    finite_path (NativeBodyPaths.terminal_prefix entryWalk inside positive best terminal)
  exact ⟨chosen,valid,witness⟩

section Actual

open NativeCuts (Clock)
open NativeRootForest (Executed)
open NativePhysicalCalendar (Sample)
open ProxyCalendar.ObservedForest (Nonnegative barrier)

local instance : Clock ℝ := ProxyCalendar.realClock

private theorem actual_position (C : Context geometry) {r : Executed (Address n) (Address n)}
    (opened : r ∈ C.run.opened) {o : Sample (Address n) (Address n) r.job.tree} (selected : o ∈ r.samples) :
    NativeSchedule.Positioned (r.job.opening r.before) (r.job.cap r.before) o.reading := by
  let init : ClosedPhysicalRoot.Book (Address n) (Address n) := NativeSelectedPaths.initial (s := s)
  have actual := NativeEntryRelease.executed_result C.rows C.seeds C.jobs init r opened
  have reading := NativeEntryRelease.reading_archived C.rows C.seeds C.jobs init r opened o selected
  let plan := NativePhysicalCalendar.compile r.job.location C.rows (r.job.layout r.before)
    (r.job.opening r.before) (r.job.cap r.before) (r.job.window_bounds r.before)
  change o.reading ∈ r.result.2 at reading
  rw [actual] at reading
  exact NativeSchedule.positioned plan r.before.next (r.job.initial r.before) o.reading reading

/-- Only the recorded selected legs need numerical predecessor
payments. The source I seed still comes from the actual registered
writer and the native root/cut release proof. -/
theorem paid (C : Context geometry) {a : Address n} (sender : Seen C a)
    {start : Fin n} {body : Fin geometry.bodyCount} (entrySite : NativeBodyPaths.BodySite geometry body start)
    (dist : Fin n → ℝ≥0) (metric : ∀ x, IsDistance (NativeSelectedPaths.graph es) s x (dist x))
    (chosen : List (RawLeg (Address n))) (valid : ∀ x w y, (x,w,y) ∈ chosen → NativeBodyPaths.Leg geometry body x w y)
    (written : DirectReceipts.Written C.rows sender.record (entry start) .receipt (dist start))
    (release : NativeEntryRelease.EntryPlacement C sender start (dist start))
    (nonnegative : ∀ job ∈ C.jobs, Nonnegative job.tree)
    (inequalities : ∀ job ∈ C.jobs, ∀ x w y, (x,w,y) ∈ chosen →
      let loc := job.location
      loc.ports.ticketRoot x < loc.ports.ticketRoot y ∨
        (loc.ports.ticketRoot x = loc.ports.ticketRoot y ∧
          loc.ports.adjust x (dist x.site) + barrier (loc.address (loc.ports.ticket x))
            (loc.address (loc.ports.ticket y)) ≤ loc.ports.adjust y (dist y.site))) :
    ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, (restrict (bodyProgram C entrySite dist metric) chosen valid).Paid
      r.job.location o := by
  intro r opened o selected
  refine ⟨?_,?_⟩
  · intro v isSeed due _
    change v = entry start at isSeed
    subst v
    cases release with
    | laterRoot forward =>
      exact NativeEntryRelease.forward_entry C sender start (dist start) written forward r opened o selected due
    | sameRoot home distinct bound =>
      exact NativeEntryRelease.same_root_entry C sender start (dist start) written home distinct bound r opened o selected due
  · intro x y w step admitted
    have job := (NativeRootForest.entered C.rows C.seeds C.jobs (NativeSelectedPaths.initial (s := s)) r opened).1
    exact NativePhysicalCalendar.gate_predecessor r.job.location (nonnegative r.job job)
      (actual_position C opened selected) (inequalities r.job job x w y step) admitted

/-- Any paid finite chosen chain from the actual exterior I write can
mature its requested real terminal. No other tight body legs need be
paid, and the donor reads the terminal's exact retired clone. -/
theorem realized_terminal (C : Context geometry) {x start v : Fin n} {z : ℝ≥0}
    (writer : NativeExteriorWriters.Writer C x z) (i : Fin m)
    (edge : OriginalOutput.Incident (NativeSelectedPaths.graph es) i x ((HardeningPipeline.edges es).get i).weight start)
    (outside : NativeRoles.Boundary (NativeRoles.table geometry) x start)
    (soft : ((NativeRoles.table geometry).get start).hard = false)
    (eligible : NativeExteriorWriters.Eligible writer start ((HardeningPipeline.edges es).get i).weight)
    {body : Fin geometry.bodyCount} (entrySite : NativeBodyPaths.BodySite geometry body start)
    (dist : Fin n → ℝ≥0) (metric : ∀ x, IsDistance (NativeSelectedPaths.graph es) s x (dist x))
    (tight : z+((HardeningPipeline.edges es).get i).weight = dist start)
    (release : NativeEntryRelease.EntryPlacement C writer.seen start (dist start))
    (chosen : List (RawLeg (Address n))) (valid : ∀ x w y, (x,w,y) ∈ chosen → NativeBodyPaths.Leg geometry body x w y)
    (nonnegative : ∀ job ∈ C.jobs, Nonnegative job.tree)
    (inequalities : ∀ job ∈ C.jobs, ∀ x w y, (x,w,y) ∈ chosen →
      let loc := job.location
      loc.ports.ticketRoot x < loc.ports.ticketRoot y ∨
        (loc.ports.ticketRoot x = loc.ports.ticketRoot y ∧
          loc.ports.adjust x (dist x.site) + barrier (loc.address (loc.ports.ticket x))
            (loc.address (loc.ports.ticket y)) ≤ loc.ports.adjust y (dist y.site)))
    {clock clone : NativeRoles.Role} (seen : Seen C ⟨v,clock⟩)
    (onPath : Protected (NativeBodyPaths.Seed start) (fun x w y => (x,w,y) ∈ chosen) ⟨v,clone⟩)
    (due : let loc := seen.rootRun.job.location
      let q : Address n := ⟨v,clone⟩
      loc.ports.ticketRoot q < loc.ports.root ∨
        (loc.ports.ticketRoot q = loc.ports.root ∧
          loc.ports.adjust q (dist v) + barrier (loc.address (loc.ports.ticket q)) seen.sample.reading.address ≤
            seen.sample.reading.event.key)) :
    ∃ donor : NativeExteriorWriters.Writer C v (dist v),
      donor.clock = clock ∧ donor.source = ⟨clone,.terminal ⟨v,clock⟩⟩ ∧ donor.seen.record = seen.record := by
  let program := restrict (bodyProgram C entrySite dist metric) chosen valid
  have written := NativeEntryRelease.registered_entry C writer i edge outside soft eligible
  rw [tight] at written
  have allPaid := paid C writer.seen entrySite dist metric chosen valid written release nonnegative inequalities
  have adjust (job : NativeRootForest.Job (Address n) (Address n)) (inJobs : job ∈ C.jobs) :
      ∀ x, Monotone (job.location.ports.adjust x) := by
    obtain ⟨bottom,ports⟩ := C.ports job inJobs
    rw [ports]
    exact fun x => NativeRoles.adjusted_mono (NativeRoles.table geometry) bottom x
  have closed := NativePassiveReceipts.forest_exact program C.seeds C.jobs (NativeSelectedPaths.initial (s := s))
    (NativePassiveReceipts.initial_good program (NativeSelectedPaths.hard s) rfl) adjust allPaid
  have retired := (closed.2 seen.rootRun seen.opened seen.sample seen.archived).2 ⟨v,clone⟩ onPath
    (NativePhysicalCalendar.gate_deadline seen.rootRun.job.location
      (actual_position C seen.opened seen.archived) due)
  exact ⟨NativeExteriorWriters.Writer.terminal seen clone retired,rfl,rfl,rfl⟩

end Actual

end UndirectedSSSP.NativeSelectedLegs
