import NativeActivePropagation
import NativeReadyChronology

/-! An exact first-group ready price can secure the next real J/E/H.
The native execution supplies the earlier consuming callback and its
literal offer. The current analytical writer pays the ideal barrier. -/

noncomputable section

namespace UndirectedSSSP.NativeReadyActivation

open scoped NNReal
open NativeCuts (Clock Cut)
open NativeRoles (Address)
open NativeSelectedPaths (Context Seen CoversSite graph initial)
open NativeActivePropagation (ClockPlacement)
open NativeJobChronology (opened_unique)
open NativePhysicalCalendar (Sample)
open NativeRootForest (Executed)
open ProxyCalendar.ObservedForest (Nonnegative barrier)
open ProxyCalendar (Fire)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {geometry : HardeningPipeline.Geometry es p}

private def sample_seen (C : Context geometry) {r : Executed (Address n) (Address n)}
    (opened : r ∈ C.run.opened) (o : Sample (Address n) (Address n) r.job.tree) (archived : o ∈ r.samples)
    (home : r.job.id = C.placed.root o.handle) : Seen C o.handle := by
  let b := initial (n := n) (s := s)
  have origin := NativeRootForest.entered C.rows C.seeds C.jobs b r opened
  have beforeSound := (NativeRootForest.run_sound C.rows C.seeds C.jobs b
    (PhysicalBusiness.initial_sound _ _ _ (NativeSelectedPaths.hard s) rfl)).2 r opened |>.1
  have start := NativePhysicalCalendar.initial_valid r.job.location C.rows r.before (r.job.quote r.before)
    (r.job.opening r.before) s beforeSound
  have spec := NativePhysicalCalendar.run_spec r.job.location C.rows (r.job.layout r.before)
    (r.job.opening r.before) (r.job.cap r.before) (r.job.window_bounds r.before) (r.job.initial r.before) s start
  have actual := NativeEntryRelease.executed_result C.rows C.seeds C.jobs b r opened
  have stored := archived
  change o ∈ r.result.1.samples at stored
  rw [actual] at stored
  have logged := spec.1.2 o stored
  have extendsBook := origin.2.2.2
  have actualEvent : (o.handle,o.reading.event) ∈ r.after.events := by
    change _ ∈ r.result.1.book.events
    rw [actual]
    exact logged.event
  have actualSample : (o.reading.event,o.snapshot) ∈ r.after.samples := by
    change _ ∈ r.result.1.book.samples
    rw [actual]
    exact logged.sample
  have actualRead := NativeEntryRelease.reading_archived C.rows C.seeds C.jobs b r opened o archived
  exact ⟨r,opened,o,rfl,List.mem_map.mpr ⟨o.reading,actualRead,rfl⟩,
    ⟨logged.assigned,extendsBook.event _ actualEvent,extendsBook.sample _ actualSample,logged.template,logged.passive⟩,
    home,archived⟩

private theorem enabled_of_seen (C : Context geometry) {a : Address n} (known : Seen C a) :
    GraphForest.rootEnabled C.seeds C.run.book (C.placed.root a) = true := by
  have trace := NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) known.rootRun known.opened
  rw [← known.home]
  apply (GraphActivation.enabled_iff ..).mpr
  rcases trace.2.2.1 with seed | ⟨o,heard,dest,early⟩
  · exact .inl seed
  · have advances : GraphActivation.Extension known.rootRun.before known.rootRun.after := by
      rw [trace.2.1]
      exact (known.rootRun.job.origin C.rows known.rootRun.before).1
    exact .inr ⟨o,trace.2.2.2.offer _ (advances.offer _ heard),dest,early⟩

private theorem allocated {C : Context geometry} {a : Address n} (seen : Seen C a)
    (r : Executed (Address n) (Address n)) (same : seen.rootRun = r) :
    r.job.location.handle (NativeSeenPrices.inJob seen r same).reading.address = some a := by
  cases same
  exact seen.logged.assigned.trans (congrArg some seen.handle)

private theorem ready_same (C : Context geometry) {a head : Address n} (ideal : Seen C a)
    (same : C.placed.root head = C.placed.root a) (nonnegative : Nonnegative ideal.rootRun.job.tree)
    (different : a ≠ head)
    (allocatedHead : ∀ site, ideal.rootRun.job.location.handle site = some head → ideal.rootRun.job.location.address head = site)
    (limit : ℝ) (paid : ideal.record.1.key + barrier ideal.sample.reading.address (ideal.rootRun.job.location.address head) ≤ limit)
    (item : ReadyItems.Registration C.rows) (matching : ReadyItems.Matching item ideal.record.1)
    (z : ℝ≥0) (raw : ideal.record.2.bank.done item.batch.ticket = some z)
    (row : PhysicalBusiness.Row (graph es) Address.site item.batch.ticket) (installed : row ∈ item.batch.rows)
    (candidate : ℝ) (intended : RegisteredReceivers.intended z row = some
      (NativeRoles.fire (NativeRoles.table geometry) C.placed head,candidate))
    (value : candidate ≤ limit) (cover : CoversSite C head) :
    ∃ receiver : Seen C head, receiver.record.1.key ≤ limit := by
  obtain ⟨receiver⟩ := NativeSelectedPaths.seen_of_enabled C head cover (same.symm ▸ enabled_of_seen C ideal)
  let r := ideal.rootRun
  let equality := NativeSeenPrices.shared_job ideal receiver same
  let obtained := NativeSeenPrices.inJob receiver r equality
  have typed := allocated receiver r equality
  have addr := allocatedHead _ typed
  have distinct : ideal.sample.reading.address ≠ obtained.reading.address := by
    intro common
    have prev := ideal.logged.assigned.trans (congrArg some ideal.handle)
    change r.job.location.handle ideal.sample.reading.address = some a at prev
    rw [common] at prev
    exact different (Option.some.inj (prev.symm.trans typed))
  have belong := (NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) r ideal.opened).1
  obtain ⟨bottom,ports⟩ := C.ports r.job belong
  have registered : NativePrices.Registered r.job.location.ports C.rows := by
    rw [ports]
    exact NativeRoles.compile_registered geometry C.factor C.placed C.ready r.job.id bottom
  have exactAddress (a : Address n) : (r.job.location.ports.template a).address = a.index.val := by
    rw [ports]
    rfl
  have injective : Function.Injective (fun a => (r.job.location.ports.template a).address) := by
    intro a b same
    change (r.job.location.ports.template a).address = (r.job.location.ports.template b).address at same
    rw [exactAddress,exactAddress] at same
    exact Address.index_injective (Fin.ext same)
  have read := NativeEntryRelease.reading_archived C.rows C.seeds C.jobs (initial (s := s))
    r ideal.opened obtained (NativeSeenPrices.inJob_mem receiver r equality)
  let destination := NativeRoles.fire (NativeRoles.table geometry) C.placed head
  have home : destination.root = r.job.id := same.trans ideal.home.symm
  have matchAddr : destination.address = obtained.reading.event.address := by
    rw [NativeSeenPrices.inJob_event,receiver.address]
    rfl
  have atLeaf : r.job.location.address (r.job.location.ports.destination destination) = obtained.reading.address := by
    have points : r.job.location.ports.destination destination = head := by
      rw [ports]
      exact NativeRoles.Address.decode_index s head
    rwa [points]
  have itemHome : r.job.id = item.root := ideal.home.trans (ideal.root.symm.trans matching.2.1)
  have numeric : ideal.sample.reading.event.key + barrier ideal.sample.reading.address obtained.reading.address ≤ limit := by
    rw [← addr]
    exact paid
  have timely := NativeReadyChronology.opened_proxy_deadline C.rows item C.seeds C.jobs C.ordered (NativeSelectedPaths.hard s)
    r ideal.opened itemHome registered injective nonnegative ideal.sample ideal.archived matching z raw obtained.reading read
    distinct row installed destination home matchAddr atLeaf candidate limit intended numeric value
  exact ⟨receiver,by rwa [NativeSeenPrices.inJob_event] at timely⟩

/-- A named ready item supplies a real timely receiving callback. In a
later root use the actual earlier consumer's finite offer for activation;
in a shared root use the ideal writer's barrier and the consumer's
literal retained frontier. -/
theorem observe_ready (C : Context geometry) {a head : Address n} (ideal : Seen C a)
    (item : ReadyItems.Registration C.rows) (matching : ReadyItems.Matching item ideal.record.1)
    (z : ℝ≥0) (raw : ideal.record.2.bank.done item.batch.ticket = some z)
    (row : PhysicalBusiness.Row (graph es) Address.site item.batch.ticket) (installed : row ∈ item.batch.rows)
    (candidate limit : ℝ) (intended : RegisteredReceivers.intended z row = some
      (NativeRoles.fire (NativeRoles.table geometry) C.placed head,candidate))
    (value : candidate ≤ limit) (placement : ClockPlacement C ideal head limit)
    (homeHandles : ∀ o ∈ ideal.rootRun.samples, ideal.rootRun.job.id = C.placed.root o.handle)
    (cover : CoversSite C head) :
    ∃ receiver : Seen C head, receiver.record.1.key ≤ limit := by
  cases placement with
  | later forward =>
    let r := ideal.rootRun
    have itemHome : r.job.id = item.root := ideal.home.trans (ideal.root.symm.trans matching.2.1)
    have history := NativeReadyChronology.opened_history C.rows item C.seeds C.jobs C.ordered
      (NativeSelectedPaths.hard s) r ideal.opened itemHome
    obtain ⟨past,recorded,serial,outbox⟩ := history.observed ideal.sample ideal.archived matching z raw
    let earlier := sample_seen C ideal.opened past recorded (homeHandles past recorded)
    have sent := outbox.2.2 row installed _ candidate intended
    have beforeRoot : C.placed.root past.handle < C.placed.root head :=
      (homeHandles past recorded).symm.trans_lt (ideal.home.trans_lt forward)
    exact NativeActivePropagation.seen_of_offer C earlier candidate limit sent value (.later beforeRoot) cover
  | shared same nonnegative different allocatedHead paid =>
    exact ready_same C ideal same nonnegative different allocatedHead limit paid item matching z raw row installed candidate
      intended value cover

section Suffix

open OriginalOutput (Incident IsDistance)
open NativePassiveReceipts (Program)
open RawRetirement (Protected)

abbrev J (v : Fin n) : Address n := ⟨v,.sentinel⟩
abbrev receipt (v : Fin n) : Address n := ⟨v,.receipt⟩

/-- One real first-group callback can serve another vertex in the same
root, body, and actual active container. -/
def SameContainer (C : Context geometry) (current target : Fin n) : Prop :=
  C.placed.root (J current) = C.placed.root (J target) ∧
    C.placed.container (J current) = C.placed.container (J target) ∧
    ((NativeRoles.table geometry).get current).body = ((NativeRoles.table geometry).get target).body

structure Served (C : Context geometry) (dist : Fin n → ℝ≥0) (limit : Fin n → ℝ) (v : Fin n) where
  observer : Fin n
  event : Seen C (J observer)
  scope : SameContainer C observer v
  key : event.record.1.key ≤ limit v
  exactRaw : event.record.2.bank.done (receipt v) = some (dist v)

/-- A chosen ready transmission retains its original incidence, the
particular retired receipt, and the actual compiled scalar row. -/
structure ReadySend (C : Context geometry) (dist : Fin n → ℝ≥0) (x : Fin n) (target : Address n) where
  id : Fin m
  item : ReadyItems.Registration C.rows
  donor : item.batch.ticket = receipt x
  edge : Incident (graph es) id item.batch.ticket.site ((HardeningPipeline.edges es).get id).weight target.site
  tight : dist x + ((HardeningPipeline.edges es).get id).weight = dist target.site
  installed : (PhysicalBusiness.Row.scalar target id ((HardeningPipeline.edges es).get id).weight edge
    (NativeRoles.fire (NativeRoles.table geometry) C.placed target) (NativeRoles.phase (NativeRoles.table geometry) target)) ∈
    item.batch.rows

def ReadySend.price {C : Context geometry} {dist : Fin n → ℝ≥0} {x : Fin n} {target : Address n}
    (step : ReadySend C dist x target) : ℝ :=
  NativeActivePropagation.candidate geometry (dist x) ((HardeningPipeline.edges es).get step.id).weight target

theorem ReadySend.price_at_head {C : Context geometry} {dist : Fin n → ℝ≥0} {x : Fin n} {target : Address n}
    (step : ReadySend C dist x target) :
    step.price = (dist target.site : ℝ) + (NativeRoles.phase (NativeRoles.table geometry) target).offset := by
  have tight : (dist x : ℝ) + (((HardeningPipeline.edges es).get step.id).weight : ℝ) = (dist target.site : ℝ) := by
    exact_mod_cast step.tight
  simp only [ReadySend.price,NativeActivePropagation.candidate,tight]

/-- The compiled ready row of a served site reaches a real head at
its deadline, without a new callback at the ready site itself. -/
theorem ReadySend.observe {C : Context geometry} {dist : Fin n → ℝ≥0} {limit : Fin n → ℝ}
    {x : Fin n} {target : Address n} (step : ReadySend C dist x target)
    (current : Served C dist limit x) (deadline : ℝ) (price : step.price ≤ deadline)
    (matching : ReadyItems.Matching step.item current.event.record.1)
    (placement : ClockPlacement C current.event target deadline)
    (handles : ∀ o ∈ current.event.rootRun.samples, current.event.rootRun.job.id = C.placed.root o.handle)
    (covered : CoversSite C target) :
    ∃ seen : Seen C target, seen.record.1.key ≤ deadline := by
  have raw : current.event.record.2.bank.done step.item.batch.ticket = some (dist x) := by
    rw [step.donor]
    exact current.exactRaw
  exact observe_ready C current.event step.item matching (dist x) raw _ step.installed step.price deadline
    rfl price placement handles covered

/-- Each selected step either keeps the current actual J with a
ready admitted receipt in its container, or pays one physical ready
transmission to the registered J of the next vertex. -/
inductive Advancement {C : Context geometry} {dist : Fin n → ℝ≥0} {limit : Fin n → ℝ}
    {metric : ∀ v, IsDistance (graph es) s v (dist v)}
    {x y : Fin n} (program : Program C.rows s) (send : ReadySend C dist x (J y)) (current : Served C dist limit x) : Prop
  | reuse (same : SameContainer C current.observer y) (key : current.event.record.1.key ≤ limit y)
      (populated : ∃ z, current.event.record.2.bank.done (receipt y) = some z)
  | transmit (matching : ReadyItems.Matching send.item current.event.record.1)
      (placement : ClockPlacement C current.event (J y) (limit y))
      (handles : ∀ o ∈ current.event.rootRun.samples, current.event.rootRun.job.id = C.placed.root o.handle)
      (price : send.price ≤ limit y) (cover : CoversSite C (J y))
      (due : ∀ seen : Seen C (J y), let loc := seen.rootRun.job.location
        loc.ports.ticketRoot (receipt y) < loc.ports.root ∨
          (loc.ports.ticketRoot (receipt y) = loc.ports.root ∧
            loc.ports.adjust (receipt y) (program.truth (receipt y)) +
              barrier (loc.address (loc.ports.ticket (receipt y))) seen.sample.reading.address ≤
            (NativeRoles.baselines geometry dist metric).baseline (J y).index.val))

structure Step (C : Context geometry) (dist : Fin n → ℝ≥0)
    (metric : ∀ v, IsDistance (graph es) s v (dist v)) (limit : Fin n → ℝ) (program : Program C.rows s)
    (x y : Fin n) where
  row : ReadySend C dist x (J y)
  path : Protected program.seed program.leg (receipt y)
  available : ∀ current : Served C dist limit x, Advancement (metric := metric) program row current

private theorem kept_exact (C : Context geometry) {a : Address n} (observed : Seen C a)
    (program : Program C.rows s) (paid : ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, program.Paid r.job.location o)
    (ticket : Address n) (path : Protected program.seed program.leg ticket)
    (dist : Fin n → ℝ≥0) (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (existsRaw : ∃ z, observed.record.2.bank.done ticket = some z) :
    observed.record.2.bank.done ticket = some (dist ticket.site) := by
  have adjust (job : NativeRootForest.Job (Address n) (Address n)) (inJobs : job ∈ C.jobs) :
      ∀ x, Monotone (job.location.ports.adjust x) := by
    obtain ⟨bottom,ports⟩ := C.ports job inJobs
    rw [ports]
    exact fun x => NativeRoles.adjusted_mono (NativeRoles.table geometry) bottom x
  have history := NativePassiveReceipts.forest_exact program C.seeds C.jobs (initial (s := s))
    (NativePassiveReceipts.initial_good program (NativeSelectedPaths.hard s) rfl) adjust paid
  obtain ⟨z,read⟩ := existsRaw
  have recorded := history.2 observed.rootRun observed.opened observed.sample observed.archived
  have exactRaw := recorded.1 path read
  have exactDist : program.truth ticket = dist ticket.site :=
    le_antisymm ((program.metric ticket).2 _ (metric ticket.site).1)
      ((metric ticket.site).2 _ (program.metric ticket).1)
  exact (exactRaw.trans exactDist) ▸ read

/-- Realize a chosen suffix step. The reuse branch keeps the current
observer, and the next-clock branch obtains a real J and its exact raw
current the actual ready send and the already verified passive program. -/
theorem Step.realize {C : Context geometry} {dist : Fin n → ℝ≥0}
    {metric : ∀ v, IsDistance (graph es) s v (dist v)}
    {limit : Fin n → ℝ} {program : Program C.rows s} {x y : Fin n}
    (hop : Step C dist metric limit program x y)
    (calibration : NativeSeenPrices.Calibrated C dist metric)
    (paid : ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, program.Paid r.job.location o)
    (current : Served C dist limit x) : Nonempty (Served C dist limit y) := by
  cases hop.available current with
  | reuse scope key raw =>
    exact ⟨⟨current.observer,current.event,scope,key,kept_exact C current.event program paid (receipt y)
      hop.path dist metric raw⟩⟩
  | transmit matchAt placement handles price cover due =>
    obtain ⟨receiver,upper⟩ := hop.row.observe current (limit y) price matchAt placement handles cover
    have exactRaw := NativeActivePropagation.read_paid_ticket C receiver dist metric calibration program paid
      (receipt y) hop.path (due receiver)
    exact ⟨⟨y,receiver,⟨rfl,rfl,rfl⟩,upper,exactRaw⟩⟩

/-- A finite selected high suffix. Each edge has its original registered
ready item, with geometry deciding the reuse or timely receiver case. -/
inductive Suffix (C : Context geometry) (dist : Fin n → ℝ≥0)
    (metric : ∀ v, IsDistance (graph es) s v (dist v)) (limit : Fin n → ℝ) (program : Program C.rows s) :
    Fin n → Fin n → Prop
  | empty (v : Fin n) : Suffix C dist metric limit program v v
  | snoc {x y z : Fin n} : Suffix C dist metric limit program x y →
      Step C dist metric limit program y z → Suffix C dist metric limit program x z

/-- Every finite chosen suffix preserves an exact served raw price with
the paid key bound. The analytical step count is the path length,
independent of the actual serial order of the chosen J observations. -/
theorem Suffix.realize {C : Context geometry} {dist : Fin n → ℝ≥0}
    {metric : ∀ v, IsDistance (graph es) s v (dist v)} {limit : Fin n → ℝ}
    {program : Program C.rows s} {x y : Fin n} (suffix : Suffix C dist metric limit program x y)
    (calibration : NativeSeenPrices.Calibrated C dist metric)
    (paid : ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, program.Paid r.job.location o)
    (current : Served C dist limit x) : Nonempty (Served C dist limit y) := by
  induction suffix with
  | empty => exact ⟨current⟩
  | snoc _ hop ih =>
    obtain ⟨reached⟩ := ih
    exact hop.realize calibration paid reached

/-- A final ready row reaches the real E or H and matures its separately
protected clone after a finite high suffix. -/
theorem ReadySend.mature_terminal {C : Context geometry} {dist : Fin n → ℝ≥0}
    {metric : ∀ v, IsDistance (graph es) s v (dist v)} {limit : Fin n → ℝ}
    {program : Program C.rows s} {x y : Fin n} {role clone : NativeRoles.Role}
    (step : ReadySend C dist x ⟨y,role⟩) (current : Served C dist limit x)
    (calibration : NativeSeenPrices.Calibrated C dist metric)
    (paid : ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, program.Paid r.job.location o)
    (deadline : ℝ) (price : step.price ≤ deadline) (matching : ReadyItems.Matching step.item current.event.record.1)
    (placement : ClockPlacement C current.event ⟨y,role⟩ deadline)
    (handles : ∀ o ∈ current.event.rootRun.samples, current.event.rootRun.job.id = C.placed.root o.handle)
    (cover : CoversSite C ⟨y,role⟩) (selected : Protected program.seed program.leg ⟨y,clone⟩)
    (due : ∀ seen : Seen C ⟨y,role⟩, let loc := seen.rootRun.job.location
      let q : Address n := ⟨y,clone⟩
      loc.ports.ticketRoot q < loc.ports.root ∨
        (loc.ports.ticketRoot q = loc.ports.root ∧
          loc.ports.adjust q (program.truth q) + barrier (loc.address (loc.ports.ticket q)) seen.sample.reading.address ≤
          (NativeRoles.baselines geometry dist metric).baseline (Address.index ⟨y,role⟩).val)) :
    ∃ writer : NativeExteriorWriters.Writer C y (dist y), writer.clock = role ∧
      writer.source = ⟨clone,.terminal ⟨y,role⟩⟩ ∧ writer.seen.record.1.key ≤ deadline := by
  obtain ⟨seen,upper⟩ := step.observe current deadline price matching placement handles cover
  have raw := NativeActivePropagation.read_paid_ticket C seen dist metric calibration program paid ⟨y,clone⟩ selected (due seen)
  exact ⟨NativeExteriorWriters.Writer.terminal seen clone raw,rfl,rfl,upper⟩

/-- Start the ready suffix at an actual timely sentinel produced by an
ordinary J or H send, with the protected receipt read at that sentinel. -/
theorem start_active (C : Context geometry) {x y : Fin n} {d : ℝ≥0}
    (writer : NativeExteriorWriters.Writer C x d) (usable : NativeActivePropagation.ActiveDonor x writer.source)
    {body : Fin geometry.bodyCount} (tail : NativeBodyPaths.BodySite geometry body x)
    (head : NativeBodyPaths.BodySite geometry body y)
    (i : Fin m) (edge : Incident (graph es) i x ((HardeningPipeline.edges es).get i).weight y)
    (dist : Fin n → ℝ≥0) (metric : ∀ u, IsDistance (graph es) s u (dist u)) (limit : Fin n → ℝ)
    (price : NativeActivePropagation.candidate geometry d ((HardeningPipeline.edges es).get i).weight (J y) ≤ limit y)
    (placement : ClockPlacement C writer.seen (J y) (limit y)) (cover : CoversSite C (J y))
    (calibration : NativeSeenPrices.Calibrated C dist metric) (program : Program C.rows s)
    (paid : ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, program.Paid r.job.location o)
    (path : Protected program.seed program.leg (receipt y))
    (due : ∀ seen : Seen C (J y), let loc := seen.rootRun.job.location
      loc.ports.ticketRoot (receipt y) < loc.ports.root ∨
        (loc.ports.ticketRoot (receipt y) = loc.ports.root ∧
          loc.ports.adjust (receipt y) (program.truth (receipt y)) +
            barrier (loc.address (loc.ports.ticket (receipt y))) seen.sample.reading.address ≤
          (NativeRoles.baselines geometry dist metric).baseline (J y).index.val)) :
    Nonempty (Served C dist limit y) := by
  obtain ⟨receiver,upper,exactRaw⟩ := NativeActivePropagation.observe_active_paid C writer usable tail head i edge
    (.inl rfl) (limit y) price placement cover dist metric calibration program paid (receipt y) path due
  exact ⟨⟨y,receiver,⟨rfl,rfl,rfl⟩,upper,exactRaw⟩⟩

/-- Start from an already-ready J receipt at the current compatible
observer. This does not require an independent clock at that receipt's
physical vertex. -/
theorem start_ready (C : Context geometry) {x y : Fin n} (current : Seen C (J x))
    (dist : Fin n → ℝ≥0) (metric : ∀ u, IsDistance (graph es) s u (dist u)) (limit : Fin n → ℝ)
    (scope : SameContainer C x y) (key : current.record.1.key ≤ limit y)
    (program : Program C.rows s) (paid : ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, program.Paid r.job.location o)
    (path : Protected program.seed program.leg (receipt y))
    (ready : ∃ z, current.record.2.bank.done (receipt y) = some z) :
    Nonempty (Served C dist limit y) :=
  ⟨⟨x,current,scope,key,kept_exact C current program paid (receipt y) path dist metric ready⟩⟩

end Suffix

end UndirectedSSSP.NativeReadyActivation
