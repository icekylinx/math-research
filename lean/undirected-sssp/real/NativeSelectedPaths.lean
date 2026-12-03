import NativeRootReceipts
import RegisteredReceivers
import HandledBodyAssembly

/-! Follow selected original edges through the compiled role rows and the
actual heterogeneous forest. A forward scalar row opens its cold receiving
root. The paired original physical rows give exact prices at later samples
and in the final exterior bank. -/

noncomputable section

namespace UndirectedSSSP.NativeSelectedPaths

open scoped NNReal
open NativeCuts (Clock Cut)
open NativeRoles (Address Role Placement Operation Effect Source Target ReadyPlacement attach)
open OriginalOutput (Incident IsDistance LocalCandidate OriginalWalk Reachable Walk)
open NativeRootForest (Job Executed)
open NativePhysicalCalendar (Sample Logged)
open PhysicalBusiness (Batch Body Row Order GraphRows Sound)
open ClosedPhysicalRoot (Book)
open ProxyCalendar (Fire)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k}

abbrev graph (es : OriginalMarks.Original n m) := OriginalRows.graph (HardeningPipeline.edges es)
abbrev hard (v : Fin n) : Address n := ⟨v,.hard⟩
abbrev sentinel (v : Fin n) : Address n := ⟨v,.sentinel⟩
abbrev entry (v : Fin n) : Address n := ⟨v,.entry⟩

structure Context (geometry : HardeningPipeline.Geometry es p) where
  factor : ℝ≥0
  placed : Placement n
  ready : Operation (HardeningPipeline.edges es) → Option ReadyPlacement
  seeds : List Nat
  jobs : List (Job (Address n) (Address n))
  ordered : jobs.Pairwise (fun a b => a.id < b.id)
  ports : ∀ job ∈ jobs, ∃ bottom, job.location.ports = NativeRoles.ports geometry placed job.id bottom

variable {geometry : HardeningPipeline.Geometry es p}

abbrev Context.rows (C : Context geometry) : GraphRows (graph es) Address.site :=
  NativeRoles.compile geometry C.factor C.placed C.ready

abbrev initial : Book (Address n) (Address n) := GraphForest.initial (hard s)

def Context.run (C : Context geometry) : NativeRootForest.Result (Address n) (Address n) :=
  NativeRootForest.run C.rows C.seeds C.jobs (initial (s := s))

/-- The layout provides a real typed handle for this role. Its coverage
requires only a sound input book at the root, without assuming any
sample, incoming offer, or raw value from the global run. -/
def CoversSite (C : Context geometry) (a : Address n) : Prop :=
  ∃ job ∈ C.jobs, job.id = C.placed.root a ∧ job.handles.Owns a ∧
    ∀ b, Sound (graph es) s Address.site b.physical → job.Covers C.rows b

structure Seen (C : Context geometry) (a : Address n) where
  rootRun : Executed (Address n) (Address n)
  opened : rootRun ∈ C.run.opened
  sample : Sample (Address n) (Address n) rootRun.job.tree
  handle : sample.handle = a
  firing : sample.reading.event ∈ rootRun.fires
  logged : Logged rootRun.job.location C.rows sample C.run.book
  home : rootRun.job.id = C.placed.root a
  archived : sample ∈ rootRun.samples

abbrev Seen.record {C : Context geometry} {a : Address n} (seen : Seen C a) : Fire × Body (Address n) :=
  (seen.sample.reading.event,seen.sample.snapshot)

theorem Seen.root {C : Context geometry} {a : Address n} (seen : Seen C a) :
    seen.record.1.root = C.placed.root a := by
  change seen.sample.reading.event.root = _
  rw [seen.logged.template]
  exact seen.home

theorem Seen.address {C : Context geometry} {a : Address n} (seen : Seen C a) :
    seen.record.1.address = a.index.val := by
  have known := NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) seen.rootRun seen.opened
  obtain ⟨bottom,ports⟩ := C.ports seen.rootRun.job known.1
  change seen.sample.reading.event.address = _
  rw [seen.logged.template,ports,seen.handle]
  rfl

private theorem initial_sound : Sound (graph es) s Address.site (initial (s := s)).physical :=
  PhysicalBusiness.initial_sound _ _ _ (hard s) rfl

/-- An enabled root supplies its real callback, scoped to that root's
typed schedule and retained in the final native forest book. -/
theorem seen_of_enabled (C : Context geometry) (a : Address n) (cover : CoversSite C a)
    (enabled : GraphForest.rootEnabled C.seeds C.run.book (C.placed.root a) = true) :
    Nonempty (Seen C a) := by
  obtain ⟨job,belongs,home,owned,complete⟩ := cover
  have on : GraphForest.rootEnabled C.seeds C.run.book job.id = true := home ▸ enabled
  obtain ⟨r,opened,same⟩ := NativeRootForest.activated C.rows C.seeds C.jobs C.ordered (initial (s := s)) job belongs on
  have origin := NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) r opened
  have valid := (NativeRootForest.run_sound C.rows C.seeds C.jobs (initial (s := s)) initial_sound).2 r opened |>.1
  subst job
  obtain ⟨sample,present,handle⟩ := complete r.before valid a owned
  let start := r.job.initial r.before
  have known := NativePhysicalCalendar.initial_valid r.job.location C.rows r.before (r.job.quote r.before)
    (r.job.opening r.before) s valid
  have spec := NativePhysicalCalendar.run_spec r.job.location C.rows (r.job.layout r.before)
    (r.job.opening r.before) (r.job.cap r.before) (r.job.window_bounds r.before) start s known
  have logged := spec.1.2 sample present
  have archive : (r.job.run C.rows r.before).samples.map Sample.reading =
      (r.job.run C.rows r.before).readings.reverse := by
    have empty : start.samples = [] := rfl
    simpa only [Job.run,Executed.samples,Executed.readings,empty,List.map_nil,List.append_nil] using spec.2.2.2.2.2
  have read : sample.reading ∈ (r.job.run C.rows r.before).samples.map Sample.reading :=
    List.mem_map.mpr ⟨sample,present,rfl⟩
  have reading : sample.reading ∈ (r.job.run C.rows r.before).readings := by
    apply List.mem_reverse.mp
    rw [← archive]
    exact read
  have fired : sample.reading.event ∈ (r.job.run C.rows r.before).fires :=
    List.mem_map.mpr ⟨sample.reading,reading,rfl⟩
  have ext : GraphActivation.Extension (r.job.run C.rows r.before).after C.run.book :=
    origin.2.1 ▸ origin.2.2.2
  let observed := r.job.run C.rows r.before
  have actuallyOpened : observed ∈ C.run.opened := by
    change r.job.run C.rows r.before ∈ C.run.opened
    rw [← origin.2.1]
    exact opened
  exact ⟨⟨observed,actuallyOpened,sample,handle,fired,
    ⟨logged.assigned,ext.event _ logged.event,ext.sample _ logged.sample,logged.template,logged.passive⟩,home,present⟩⟩


private theorem honors (C : Context geometry) : RegisteredReceivers.Honors C.rows C.run.book :=
  NativeRootReceipts.preserves C.rows (RegisteredReceivers.Honors C.rows) C.seeds C.jobs
    (fun job _ => RegisteredReceivers.commit job.location.ports C.rows) (initial (s := s)) (fun _ h => by contradiction)

private theorem history (C : Context geometry) : DirectReceipts.History C.rows C.run.book :=
  NativeRootReceipts.history C.rows C.seeds C.jobs (initial (s := s))
    ⟨fun _ h => by contradiction,fun _ h => by contradiction,fun _ h => by contradiction⟩

private theorem honest (C : Context geometry) : DirectReceipts.Honest (graph es) s Address.site C.run.book :=
  NativeRootReceipts.honest C.rows C.seeds C.jobs (initial (s := s)) s
    ⟨initial_sound,fun _ h => by contradiction⟩

private theorem Seen.root_lt_serial {C : Context geometry} {x y : Address n} (early : Seen C x) (late : Seen C y)
    (forward : C.placed.root x < C.placed.root y) :
    early.record.1.serial < late.record.1.serial := by
  apply NativeRootReceipts.cross_serial C.rows C.seeds C.jobs C.ordered (initial (s := s))
    early.opened late.opened _ early.firing late.firing
  rwa [early.home,late.home]

private theorem forward_enabled {C : Context geometry} {a b : Address n} (writer : Seen C a) (scalar : ℝ)
    (forward : C.placed.root a < C.placed.root b)
    (sent : RegisteredReceivers.Archived C.run.book writer.record.1 (NativeRoles.fire (NativeRoles.table geometry) C.placed b) scalar) :
    GraphForest.rootEnabled C.seeds C.run.book (C.placed.root b) = true := by
  obtain ⟨frontier,offered⟩ := sent
  apply (GraphActivation.enabled_iff ..).mpr
  exact .inr ⟨_,offered,rfl,by change writer.record.1.root < _; rwa [writer.root]⟩

private theorem operation_registered (C : Context geometry) {op : Operation (HardeningPipeline.edges es)}
    (compiled : op ∈ NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table geometry) C.factor)
    {batch} (built : op.batch (NativeRoles.table geometry) C.placed C.ready = some batch) :
    batch ∈ C.rows.batches := by
  change batch ∈ (NativeRoles.operations _ _ _).filterMap _ ++ _
  exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨op,compiled,built⟩)

private theorem directed_compiled {edges : NativeRoles.Edges n m} {b : Nat} (cache : NativeRoles.Table n b)
    (factor : ℝ≥0) (i : Fin m) {x y : Fin n} (inc : Incident (OriginalRows.graph edges) i x (edges.get i).weight y)
    {op} (registered : op ∈ NativeRoles.directed edges cache factor i x y inc) :
    op ∈ NativeRoles.operations edges cache factor := by
  obtain ⟨e,read,_weight,ends⟩ := inc
  have stored : edges.get i = e := Option.some.inj read
  subst e
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange _,?_⟩
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact List.mem_append_left _ registered
  · exact List.mem_append_right _ registered

private def directSource (a : Address n) : Source n := ⟨a.role,.direct a⟩

private theorem hard_operand (C : Context geometry) {x y : Fin n} (i : Fin m)
    (inc : Incident (graph es) i x ((HardeningPipeline.edges es).get i).weight y)
    (hardX : ((NativeRoles.table geometry).get x).hard = true) (target : Target)
    (eligible : target ∈
      if ((NativeRoles.table geometry).get y).hard then
        ([⟨.hard,.write .direct⟩,⟨.hard,.scalar rfl⟩] : List Target)
      else [⟨.entry,.write .receipt⟩,⟨.entry,.write .exterior⟩,⟨.sentinel,.write .direct⟩,
        ⟨.early,.write .direct⟩,⟨.late,.write .direct⟩,⟨.sentinel,.scalar rfl⟩,⟨.early,.scalar rfl⟩,⟨.late,.scalar rfl⟩]) :
    attach (HardeningPipeline.edges es) i x y inc (directSource (hard x)) target ∈
      NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table geometry) C.factor := by
  apply directed_compiled _ _ _ inc
  unfold NativeRoles.directed
  simp only [hardX, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
  apply List.mem_flatMap.mpr
  refine ⟨directSource (hard x),?_,List.mem_map.mpr ⟨target,?_,rfl⟩⟩
  · simp only [NativeRoles.externalSources,hardX,ite_true,List.mem_singleton]
    rfl
  · exact eligible

private theorem direct_written {C : Context geometry} {a : Address n} (writer : Seen C a) (d : ℝ≥0)
    (source : writer.record.2.direct a = some d) {y : Fin n} (i : Fin m) (dest : Role) (order : Order)
    (inc : Incident (graph es) i a.site ((HardeningPipeline.edges es).get i).weight y)
    (registered : attach (HardeningPipeline.edges es) i a.site y inc (directSource a) ⟨dest,.write order⟩ ∈
      NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table geometry) C.factor) :
    DirectReceipts.Written C.rows writer.record ⟨y,dest⟩ order (d + ((HardeningPipeline.edges es).get i).weight) := by
  let r : Row (graph es) Address.site a := .physical ⟨y,dest⟩ i _ inc order
  let batch : Batch (graph es) Address.site := ⟨a,.direct a.index.val,[r]⟩
  have installed : batch ∈ C.rows.batches := operation_registered C registered rfl
  have donor := ExteriorWrites.direct_source batch writer.record.1 writer.record.2 d
    (congrArg PhysicalBusiness.Donor.direct writer.address.symm) source
  exact ⟨batch,installed,d,donor,i,_,inc,List.mem_singleton_self _,rfl⟩

private theorem direct_offered {C : Context geometry} {a : Address n} (writer : Seen C a) (d : ℝ≥0)
    (source : writer.record.2.direct a = some d) {y : Fin n} (i : Fin m) (dest : Role) (real : dest.real = true)
    (inc : Incident (graph es) i a.site ((HardeningPipeline.edges es).get i).weight y)
    (registered : attach (HardeningPipeline.edges es) i a.site y inc (directSource a) ⟨dest,.scalar real⟩ ∈
      NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table geometry) C.factor) :
    let b : Address n := ⟨y,dest⟩
    RegisteredReceivers.Archived C.run.book writer.record.1 (NativeRoles.fire (NativeRoles.table geometry) C.placed b)
      ((d : ℝ) + ((HardeningPipeline.edges es).get i).weight + (NativeRoles.phase (NativeRoles.table geometry) b).offset) := by
  let b : Address n := ⟨y,dest⟩
  let head := NativeRoles.fire (NativeRoles.table geometry) C.placed b
  let r : Row (graph es) Address.site a := .scalar b i _ inc head (NativeRoles.phase (NativeRoles.table geometry) b)
  let batch : Batch (graph es) Address.site := ⟨a,.direct a.index.val,[r]⟩
  have installed : batch ∈ C.rows.batches := operation_registered C registered rfl
  have donor := ExteriorWrites.direct_source batch writer.record.1 writer.record.2 d
    (congrArg PhysicalBusiness.Donor.direct writer.address.symm) source
  exact honors C writer.record writer.logged.sample batch installed d donor r (List.mem_singleton_self _) _ _ rfl

private theorem read_exact {C : Context geometry} {a b : Address n} (writer : Seen C a) (receiver : Seen C b)
    (forward : C.placed.root a < C.placed.root b) (ticket : Address n) (order : Order) (d : ℝ≥0)
    (write : DirectReceipts.Written C.rows writer.record ticket order d)
    (exactPrice : IsDistance (graph es) s ticket.site d) :
    ExteriorWrites.slot receiver.record.2 order ticket = some d :=
  NativeRootReceipts.exact_later C.rows C.seeds C.jobs s (hard s) rfl writer.record receiver.record
    writer.logged.sample receiver.logged.sample (writer.root_lt_serial receiver forward) ticket order d write exactPrice

private theorem final_exact {C : Context geometry} {a : Address n} (writer : Seen C a) (ticket : Address n)
    (order : Order) (d : ℝ≥0) (write : DirectReceipts.Written C.rows writer.record ticket order d)
    (exactPrice : IsDistance (graph es) s ticket.site d) :
    ExteriorWrites.slot C.run.book.physical order ticket = some d :=
  ExteriorWrites.exact_slot (honest C).1 order exactPrice
    ((history C).delivered writer.record writer.logged.sample ticket order d write)

/-- A tight hard-to-hard numbered edge submits the target's opening key
and writes its direct slot. A later root reads the exact same raw value. -/
theorem hard_step (C : Context geometry) {x y : Fin n} (writer : Seen C (hard x)) (d : ℝ≥0)
    (source : writer.record.2.direct (hard x) = some d) (i : Fin m)
    (inc : Incident (graph es) i x ((HardeningPipeline.edges es).get i).weight y)
    (hardX : ((NativeRoles.table geometry).get x).hard = true)
    (hardY : ((NativeRoles.table geometry).get y).hard = true)
    (forward : C.placed.root (hard x) < C.placed.root (hard y))
    (cover : CoversSite C (hard y))
    (tight : IsDistance (graph es) s y (d + ((HardeningPipeline.edges es).get i).weight)) :
    (∃ receiver : Seen C (hard y), receiver.record.2.direct (hard y) =
      some (d + ((HardeningPipeline.edges es).get i).weight)) ∧
    C.run.book.physical.direct (hard y) = some (d + ((HardeningPipeline.edges es).get i).weight) := by
  have raw := direct_written writer d source i .hard .direct inc
    (hard_operand C i inc hardX _ (by simp [hardY]))
  have sent := direct_offered writer d source i .hard rfl inc
    (hard_operand C i inc hardX _ (by simp [hardY]))
  obtain ⟨receiver⟩ := seen_of_enabled C (hard y) cover (forward_enabled writer _ forward sent)
  exact ⟨⟨receiver,read_exact writer receiver forward (hard y) .direct _ raw tight⟩,
    final_exact writer (hard y) .direct _ raw tight⟩

/-- An original tight edge out of a hard station opens the root of the
soft sentinel, gives that actual callback its exact direct receipt, and
also leaves the distinct entry's exact exterior slot for body recovery. -/
theorem soft_entry_step (C : Context geometry) {x y : Fin n} (writer : Seen C (hard x)) (d : ℝ≥0)
    (source : writer.record.2.direct (hard x) = some d) (i : Fin m)
    (inc : Incident (graph es) i x ((HardeningPipeline.edges es).get i).weight y)
    (hardX : ((NativeRoles.table geometry).get x).hard = true)
    (softY : ((NativeRoles.table geometry).get y).hard = false)
    (forward : C.placed.root (hard x) < C.placed.root (sentinel y))
    (cover : CoversSite C (sentinel y))
    (tight : IsDistance (graph es) s y (d + ((HardeningPipeline.edges es).get i).weight)) :
    (∃ receiver : Seen C (sentinel y), receiver.record.2.direct (sentinel y) =
      some (d + ((HardeningPipeline.edges es).get i).weight)) ∧
    C.run.book.physical.exterior (entry y) = some (d + ((HardeningPipeline.edges es).get i).weight) := by
  have raw := direct_written writer d source i .sentinel .direct inc
    (hard_operand C i inc hardX _ (by simp [softY]))
  have entryRaw := direct_written writer d source i .entry .exterior inc
    (hard_operand C i inc hardX _ (by simp [softY]))
  have sent := direct_offered writer d source i .sentinel rfl inc
    (hard_operand C i inc hardX _ (by simp [softY]))
  obtain ⟨receiver⟩ := seen_of_enabled C (sentinel y) cover (forward_enabled writer _ forward sent)
  exact ⟨⟨receiver,read_exact writer receiver forward (sentinel y) .direct _ raw tight⟩,
    final_exact writer (entry y) .exterior _ entryRaw tight⟩

private def SourceKept (book : Book (Address n) (Address n)) : Prop :=
  DirectReceipts.Covers book.physical (hard s) .direct 0 ∧
    ∀ record ∈ book.samples, DirectReceipts.Covers record.2 (hard s) .direct 0

private theorem source_kept (C : Context geometry) : SourceKept (s := s) C.run.book := by
  refine NativeRootReceipts.preserves C.rows (SourceKept (s := s)) C.seeds C.jobs ?_ (initial (s := s)) ?_
  · intro job _ cuts a key b before
    let c := ClosedPhysicalRoot.event job.location.ports a key b.next
    let gate := ClosedPhysicalRoot.gate job.location.ports cuts
    let snap := C.rows.passive gate c b.physical
    let front := fun target => cuts (job.location.ports.destination target)
    have retained : DirectReceipts.Covers snap (hard s) .direct 0 :=
      DirectReceipts.passive C.rows gate c b.physical (hard s) .direct 0 before.1
    constructor
    · exact ExteriorWrites.sends_keep c snap front C.rows.batches (snap,[]) (hard s) .direct 0 retained
    · intro record observed
      change record ∈ (c,snap)::b.samples at observed
      rcases List.mem_cons.mp observed with rfl | old
      · exact retained
      · exact before.2 record old
  · refine ⟨⟨0,?_ ,le_rfl⟩,fun _ h => by contradiction⟩
    simp [ExteriorWrites.slot,GraphForest.initial,PhysicalBusiness.initial,RawRetirement.write,RawRetirement.improved]

private theorem source_zero : IsDistance (graph es) s s 0 := ⟨.nil,fun _ _ => zero_le⟩

theorem source_exact (C : Context geometry) (seed : C.placed.root (hard s) ∈ C.seeds)
    (cover : CoversSite C (hard s)) :
    (∃ observed : Seen C (hard s), observed.record.2.direct (hard s) = some 0) ∧
    C.run.book.physical.direct (hard s) = some 0 := by
  have on := (GraphActivation.enabled_iff C.seeds C.run.book (C.placed.root (hard s))).mpr (.inl seed)
  obtain ⟨seen⟩ := seen_of_enabled C (hard s) cover on
  have kept := source_kept C
  exact ⟨⟨seen,ExteriorWrites.exact_slot ((honest C).2 seen.record seen.logged.sample) .direct source_zero
    (kept.2 seen.record seen.logged.sample)⟩,ExteriorWrites.exact_slot (honest C).1 .direct source_zero kept.1⟩

/-- Selected tight hard prefixes that cross only forward roots. Every
step retains its original input ID and the corresponding real handle. -/
inductive HardPrefix (C : Context geometry) : Fin n → ℝ≥0 → Prop where
  | source (hardSource : ((NativeRoles.table geometry).get s).hard = true)
      (seed : C.placed.root (hard s) ∈ C.seeds)
      (cover : CoversSite C (hard s)) : HardPrefix C s 0
  | snoc {x y : Fin n} {d : ℝ≥0} (prior : HardPrefix C x d) (i : Fin m)
      (inc : Incident (graph es) i x ((HardeningPipeline.edges es).get i).weight y)
      (hardHead : ((NativeRoles.table geometry).get y).hard = true)
      (forward : C.placed.root (hard x) < C.placed.root (hard y)) (cover : CoversSite C (hard y))
      (tight : IsDistance (graph es) s y (d + ((HardeningPipeline.edges es).get i).weight)) :
      HardPrefix C y (d + ((HardeningPipeline.edges es).get i).weight)

theorem HardPrefix.hard_end {C : Context geometry} {v : Fin n} {d : ℝ≥0} (path : HardPrefix C v d) :
    ((NativeRoles.table geometry).get v).hard = true := by
  cases path <;> assumption

theorem HardPrefix.exact {C : Context geometry} {v : Fin n} {d : ℝ≥0} (path : HardPrefix C v d) :
    (∃ seen : Seen C (hard v), seen.record.2.direct (hard v) = some d) ∧
    C.run.book.physical.direct (hard v) = some d := by
  induction path with
  | source _ seed cover => exact source_exact C seed cover
  | snoc prior i inc headHard forward cover tight ih =>
    obtain ⟨seen,raw⟩ := ih.1
    exact hard_step C seen _ raw i inc prior.hard_end headHard forward cover tight

abbrev IsHard (geometry : HardeningPipeline.Geometry es p) (v : Fin n) : Prop :=
  ((NativeRoles.table geometry).get v).hard = true

/-- The selected shortest walks to hard vertices stay among hard
stations and advance to later roots. Soft bodies are reached on a
shortest last crossing from one of those hard stations. -/
structure ForwardCover (C : Context geometry) : Prop where
  sourceHard : IsHard geometry s
  sourceSeed : C.placed.root (hard s) ∈ C.seeds
  owner : ∀ v, geometry.owner.get v = none ↔ IsHard geometry v
  hardHandles : ∀ v, IsHard geometry v → CoversSite C (hard v)
  hardRoute : ∀ v d, IsHard geometry v → IsDistance (graph es) s v d →
    Walk (graph es) (fun x _ y => IsHard geometry x ∧ IsHard geometry y ∧
      C.placed.root (hard x) < C.placed.root (hard y)) s v d
  softLast : ∀ v j d, geometry.owner.get v = some j → IsDistance (graph es) s v d →
    ∃ x y i a q, IsHard geometry x ∧ geometry.owner.get y = some j ∧
      OriginalWalk (graph es) s x a ∧ Incident (graph es) i x ((HardeningPipeline.edges es).get i).weight y ∧
      Walk (graph es) (fun u _ z => geometry.owner.get u = some j ∧ geometry.owner.get z = some j) y v q ∧
      a + ((HardeningPipeline.edges es).get i).weight + q = d

private theorem incident_weight {x y : Fin n} {i : Fin m} {w : ℝ≥0}
    (edge : Incident (graph es) i x w y) : ((HardeningPipeline.edges es).get i).weight = w := by
  obtain ⟨e,registered,weight,_⟩ := edge
  exact (congrArg OriginalOutput.Edge.weight (Option.some.inj registered)).trans weight

private theorem ForwardCover.prefix {C : Context geometry} (cover : ForwardCover C) {v : Fin n} {d : ℝ≥0}
    (route : Walk (graph es) (fun x _ y => IsHard geometry x ∧ IsHard geometry y ∧
      C.placed.root (hard x) < C.placed.root (hard y)) s v d)
    (shortest : IsDistance (graph es) s v d) : HardPrefix C v d := by
  induction route with
  | nil => exact .source cover.sourceHard cover.sourceSeed (cover.hardHandles s cover.sourceHard)
  | @snoc x y a w i prior edge eligible ih =>
    have stored := incident_weight edge
    subst w
    have last : OriginalWalk (graph es) x y (0 + ((HardeningPipeline.edges es).get i).weight) :=
      .snoc .nil edge trivial
    rw [zero_add] at last
    exact .snoc (ih (BodyAssembly.shortest_prefix prior.forget last shortest)) i edge eligible.2.1
      eligible.2.2 (cover.hardHandles y eligible.2.1) shortest

private theorem ForwardCover.hard_exact {C : Context geometry} (cover : ForwardCover C)
    {v : Fin n} {d : ℝ≥0} (marked : IsHard geometry v) (best : IsDistance (graph es) s v d) :
    (∃ seen : Seen C (hard v), seen.record.2.direct (hard v) = some d) ∧
    C.run.book.physical.direct (hard v) = some d :=
  (cover.prefix (cover.hardRoute v d marked best) best).exact

private theorem ForwardCover.body_candidate {C : Context geometry} (cover : ForwardCover C)
    {v : Fin n} {j : Fin geometry.bodyCount} {d : ℝ≥0}
    (belongs : geometry.owner.get v = some j) (best : IsDistance (graph es) s v d) :
    LocalCandidate (graph es) geometry.owner.get (fun a => C.run.book.physical.exterior (entry a)) (some j) v d := by
  obtain ⟨x,y,i,a,q,hardX,bodyY,prior,edge,suffix,total⟩ := cover.softLast v j d belongs best
  have softY : ((NativeRoles.table geometry).get y).hard = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hardY
    have unowned := (cover.owner y).mpr hardY
    rw [bodyY] at unowned
    contradiction
  have toEntry : OriginalWalk (graph es) s y (a + ((HardeningPipeline.edges es).get i).weight) :=
    .snoc prior edge trivial
  have bestEntry := BodyAssembly.shortest_prefix toEntry suffix.forget (total.symm ▸ best)
  have step : OriginalWalk (graph es) x y (0 + ((HardeningPipeline.edges es).get i).weight) :=
    .snoc .nil edge trivial
  rw [zero_add] at step
  have bestHard := BodyAssembly.shortest_prefix prior step bestEntry
  obtain ⟨writer,source⟩ := (cover.hard_exact hardX bestHard).1
  have stored := direct_written writer a source i .entry .exterior edge
    (hard_operand C i edge hardX _ (by simp [softY]))
  exact ⟨y,_,q,bodyY,final_exact writer (entry y) .exterior _ stored bestEntry,suffix,total⟩

/-- Build each induced body once, sharing the final propagated physical
book across all hard and exterior lookups. -/
def Context.answer (C : Context geometry) : Fin n → Option ℝ≥0 :=
  let physical := C.run.book.physical
  HandledBodyAssembly.assemble (HardeningPipeline.edges es)
    (fun v => physical.exterior (entry v)) (fun v => physical.direct (hard v)) geometry.owner.get

theorem Context.answer_eq (C : Context geometry) :
    C.answer = BodyAssembly.assemble (BodyAssembly.weightedRows (HardeningPipeline.edges es))
      (fun v => C.run.book.physical.exterior (entry v)) (fun v => C.run.book.physical.direct (hard v))
      geometry.owner.get (BodyAssembly.bodySites geometry.owner.get) :=
  funext (HandledBodyAssembly.assemble_eq (HardeningPipeline.edges es) _ _ _)

/-- On selected forward hard routes and hard last crossings into soft
bodies, the actual native forest and local body solves recover every
exact label. No exact raw write or callback receipt is assumed. -/
theorem answer_exact (C : Context geometry) (cover : ForwardCover C) :
    (∀ v d, C.answer v = some d ↔ IsDistance (graph es) s v d) ∧
    (∀ v, C.answer v = none ↔ ¬ Reachable (graph es) s v) := by
  rw [C.answer_eq]
  refine BodyAssembly.assemble_spec le_antisymm (BodyAssembly.weightedRows_match _)
    (fun v => C.run.book.physical.direct (hard v)) s geometry.owner.get _
    ?_ ?_ ?_ ?_ ?_
  · intro j x belongs
    exact (BodyAssembly.bodySites_mem geometry.owner.get j x).mpr belongs
  · rintro v ⟨d,walk⟩
    obtain ⟨q,atV,_⟩ := OriginalSSSP.reachable_label walk
    exact ⟨q,OriginalSSSP.exact_label atV⟩
  · exact fun v d equal => (honest C).1.2.2 (entry v) d equal
  · intro v unowned d
    have marked := (cover.owner v).mp unowned
    refine ⟨?_,fun best => (cover.hard_exact marked best).2⟩
    intro found
    have walk := (honest C).1.2.1 (hard v) d found
    obtain ⟨q,atV,_⟩ := OriginalSSSP.reachable_label walk
    have best := OriginalSSSP.exact_label atV
    have exactRaw := (cover.hard_exact marked best).2
    exact Option.some.inj (exactRaw.symm.trans found) ▸ best
  · exact fun _ _ _ belongs best => cover.body_candidate belongs best

def Context.finish (C : Context geometry) : OutputChecker.Arrays n m ℝ≥0 :=
  let answer := C.answer
  TightTreeRecovery.finish (HardeningPipeline.edges es) s (Vector.ofFn answer)

/-- The computed labels and original IDs check against the positive
input edges in this selected multi-root case. -/
theorem finish_checked (C : Context geometry) (cover : ForwardCover C) :
    OutputChecker.check C.finish s = true := by
  have answers := answer_exact C cover
  apply TightTreeRecovery.finish_checked _ le_antisymm
  constructor
  · intro v d found
    exact (answers.1 v d).mp ((Vector.getElem_ofFn v.isLt).symm.trans found)
  · intro v d walk
    obtain ⟨q,atV,_⟩ := OriginalSSSP.reachable_label walk
    have best := OriginalSSSP.exact_label atV
    exact ⟨q,(Vector.getElem_ofFn v.isLt).trans ((answers.1 v q).mpr best)⟩

end UndirectedSSSP.NativeSelectedPaths
