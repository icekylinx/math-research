import NativePassiveReceipts
import NativeChronology
import NativeExteriorWriters

/-! Release a selected I seed at actual callbacks. An earlier physical
write persists in the input bank before the passive phase. Root order,
or exclusion at one typed native cut, proves the strict predecessor. -/

noncomputable section

namespace UndirectedSSSP.NativeEntryRelease

open scoped NNReal
open NativeCuts (Clock Cut)
open NativePhysicalCalendar (Addressing Sample State)
open NativeRootForest (Job Executed)
open ClosedPhysicalRoot (Book)
open PhysicalBusiness (Body GraphRows)
open GraphActivation (Extension)
open ProxyCalendar.ObservedForest (barrier)
open ProxyCalendar (Fire)
open NativePassiveReceipts (Committed)
open NativeSchedule (Reading)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

private theorem before_extends (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T)) (b : Book A T) :
    ∀ r ∈ (NativeRootForest.run rows seeds jobs b).opened, Extension b r.before := by
  induction jobs generalizing b with
  | nil => simp [NativeRootForest.run]
  | cons job rest ih =>
    unfold NativeRootForest.run
    split
    · intro r seen
      rcases List.mem_cons.mp seen with rfl | tail
      · exact Extension.refl _
      · exact (job.origin rows b).1.trans (ih (job.run rows b).after r tail)
    · exact ih b

private theorem ordered_extension (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (ordered : jobs.Pairwise (fun a b => a.id < b.id)) (book : Book A T) :
    ∀ early ∈ (NativeRootForest.run rows seeds jobs book).opened,
      ∀ late ∈ (NativeRootForest.run rows seeds jobs book).opened,
        early.job.id < late.job.id → Extension early.after late.before := by
  induction jobs generalizing book with
  | nil => simp [NativeRootForest.run]
  | cons job rest ih =>
    unfold NativeRootForest.run
    split
    · intro early he late hl order
      rcases List.mem_cons.mp he with rfl | earlyTail
      · rcases List.mem_cons.mp hl with rfl | lateTail
        · exact False.elim (Nat.lt_irrefl _ order)
        · exact before_extends rows seeds rest (job.run rows book).after late lateTail
      · rcases List.mem_cons.mp hl with rfl | lateTail
        · have actual := (NativeRootForest.entered rows seeds rest (job.run rows book).after early earlyTail).1
          exact False.elim (Nat.lt_asymm order ((List.pairwise_cons.mp ordered).1 _ actual))
        · exact ih ordered.tail (job.run rows book).after early earlyTail late lateTail order
    · exact ih ordered.tail book

private theorem entry_history (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (book : Book A T) (history : DirectReceipts.History rows book)
    (record : Executed A T) (opened : record ∈ (NativeRootForest.run rows seeds jobs book).opened) :
    DirectReceipts.History rows record.before := by
  induction jobs generalizing book with
  | nil => simp [NativeRootForest.run] at opened
  | cons job rest ih =>
    unfold NativeRootForest.run at opened
    split at opened
    · rcases List.mem_cons.mp opened with rfl | tail
      · exact history
      · have retained := NativeRootReceipts.history rows [job.id] [job] book history
        have active : GraphForest.rootEnabled [job.id] book job.id = true :=
          (GraphActivation.enabled_iff _ _ _).mpr (.inl (List.mem_singleton_self _))
        exact ih _ (by simpa only [NativeRootForest.run,active,ite_true] using retained) tail
    · exact ih book history opened

private def EarlyReads {tree : MarkTree.Tree ℝ} (rows : GraphRows g point) (state : State A T tree) : Prop :=
  DirectReceipts.History rows state.book ∧
  (∀ o ∈ state.samples, o.reading.event.serial < state.book.next) ∧
  ∀ o ∈ state.samples, ∀ sender ∈ state.book.samples, sender.1.serial < o.reading.event.serial →
    ∀ i d, DirectReceipts.Written rows sender i .receipt d → RawRetirement.Covers (o.before.bank.raw i) d

private theorem act_earlier {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows g point)
    (site : MarkTree.Site tree) (a : A) (cuts : MarkTree.Site tree → Cut ℝ) (f : Fire) (state : State A T tree)
    (before : EarlyReads rows state) :
    EarlyReads rows (NativePhysicalCalendar.act loc rows site a cuts f state) := by
  let literal := NativePhysicalCalendar.cutsFor loc cuts
  let current := ClosedPhysicalRoot.event loc.ports a f.key state.book.next
  let sample := NativePassiveReceipts.snapshot loc rows site a cuts f state
  let after := NativePhysicalCalendar.act loc rows site a cuts f state
  have wrote : after.book = (ClosedPhysicalRoot.work loc.ports rows literal a f.key state.book).1 :=
    NativePhysicalCalendar.act_book loc rows site a cuts f state
  refine ⟨?_,?_,?_⟩
  · rw [wrote]
    exact DirectReceipts.commit loc.ports rows literal a f.key state.book before.1
  · intro o seen
    change o ∈ sample :: state.samples at seen
    rw [wrote]
    change o.reading.event.serial < state.book.next + 1
    exact (List.mem_cons.mp seen).elim
      (fun equal => equal.symm ▸ Nat.lt_succ_self state.book.next)
      (fun prior => Nat.lt_succ_of_lt (before.2.1 o prior))
  · intro o seen producer stored earlier i d write
    change o ∈ sample :: state.samples at seen
    rw [wrote] at stored
    change producer ∈ (current,sample.snapshot) :: state.book.samples at stored
    rcases List.mem_cons.mp seen with rfl | oldRead
    · rcases List.mem_cons.mp stored with rfl | oldSender
      · exact False.elim (Nat.lt_irrefl _ earlier)
      · exact before.1.delivered producer oldSender i .receipt d write
    · rcases List.mem_cons.mp stored with rfl | oldSender
      · exact False.elim (Nat.lt_asymm earlier (before.2.1 o oldRead))
      · exact before.2.2 o oldRead producer oldSender earlier i d write

omit [DecidableEq A] [DecidableEq T] in
private theorem chain_earlier {tree : MarkTree.Tree ℝ} {loc : Addressing A T tree} {rows : GraphRows g point}
    {first last : State A T tree} {n : Nat} {events : List Fire}
    [DecidableEq A] [DecidableEq T]
    (chain : ScalarExecution.Chain (Committed loc rows) n first events last) (prior : EarlyReads rows first) :
    EarlyReads rows last := by
  induction chain with
  | nil => exact prior
  | cons _ step _ ih =>
    obtain ⟨site,a,cuts,rfl⟩ := step
    exact ih (act_earlier loc rows site a cuts _ _ prior)

private theorem before_covers {tree : MarkTree.Tree ℝ} {loc : Addressing A T tree} {rows : GraphRows g point}
    {first last : State A T tree} {n : Nat} {events : List Fire}
    (chain : ScalarExecution.Chain (Committed loc rows) n first events last)
    (q : T) (d : ℝ≥0) (covered : RawRetirement.Covers (first.book.physical.bank.raw q) d)
    (past : ∀ o ∈ first.samples, RawRetirement.Covers (o.before.bank.raw q) d) :
    ∀ o ∈ last.samples, RawRetirement.Covers (o.before.bank.raw q) d := by
  induction chain with
  | nil => exact past
  | @cons _ first middle last f _ _ step _ ih =>
    obtain ⟨site,a,cuts,rfl⟩ := step
    let inherited := NativePhysicalCalendar.cutsFor loc cuts
    let c := ClosedPhysicalRoot.event loc.ports a f.key first.book.next
    let gate := ClosedPhysicalRoot.gate loc.ports inherited
    let snap := rows.passive gate c first.book.physical
    let front := fun y => inherited (loc.ports.destination y)
    apply ih
    · rw [NativePhysicalCalendar.act_book]
      exact ExteriorWrites.sends_keep c snap front rows.batches (snap,[]) q .receipt d
        (DirectReceipts.passive rows gate c first.book.physical q .receipt d covered)
    · intro o seen
      change o ∈ NativePassiveReceipts.snapshot loc rows site a cuts f first :: first.samples at seen
      rcases List.mem_cons.mp seen with rfl | old
      · exact covered
      · exact past o old

omit [DecidableEq A] in
private theorem no_samples (rows : GraphRows g point) (source : T) :
    DirectReceipts.History rows (GraphForest.initial (A := A) source) :=
  ⟨fun _ h => by contradiction,fun _ h => by contradiction,fun _ h => by contradiction⟩

private theorem executed_result (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T)) (b : Book A T)
    (r : Executed A T) (opened : r ∈ (NativeRootForest.run rows seeds jobs b).opened) :
    r.result = (r.job.run rows r.before).result := by
  have entered := (NativeRootForest.entered rows seeds jobs b r opened).2.1
  cases r with
  | mk job before result =>
    dsimp only [Job.run] at entered ⊢
    simpa only [Executed.mk.injEq,heq_eq_eq,true_and] using entered

private theorem executed_chain (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T)) (b : Book A T)
    (r : Executed A T) (opened : r ∈ (NativeRootForest.run rows seeds jobs b).opened) :
    ScalarExecution.Chain (Committed r.job.location rows) r.before.next (r.job.initial r.before)
      (r.readings.map Reading.event) r.result.1 := by
  have actual := executed_result rows seeds jobs b r opened
  change ScalarExecution.Chain _ _ _ (r.result.2.map Reading.event) r.result.1
  rw [actual]
  exact NativePassiveReceipts.job_committed r.job rows r.before

private theorem samples_in_book {tree : MarkTree.Tree ℝ} {loc : Addressing A T tree} {rows : GraphRows g point}
    {first last : State A T tree} {n : Nat} {events : List Fire}
    (chain : ScalarExecution.Chain (Committed loc rows) n first events last)
    (prior : ∀ o ∈ first.samples, (o.reading.event,o.snapshot) ∈ first.book.samples) :
    ∀ o ∈ last.samples, (o.reading.event,o.snapshot) ∈ last.book.samples := by
  induction chain with
  | nil => exact prior
  | @cons _ first _ _ f _ _ step _ ih =>
    obtain ⟨site,a,cuts,rfl⟩ := step
    apply ih
    intro o observed
    let sample := NativePassiveReceipts.snapshot loc rows site a cuts f first
    change o ∈ sample :: first.samples at observed
    rw [NativePhysicalCalendar.act_book]
    change (o.reading.event,o.snapshot) ∈ (sample.reading.event,sample.snapshot) :: first.book.samples
    rcases List.mem_cons.mp observed with rfl | old
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (prior o old)

private theorem reading_archived (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T)) (b : Book A T)
    (r : Executed A T) (opened : r ∈ (NativeRootForest.run rows seeds jobs b).opened)
    (o : Sample A T r.job.tree) (sampled : o ∈ r.samples) :
    o.reading ∈ r.readings := by
  let template := NativeSchedule.compile (r.job.layout r.before) (r.job.opening r.before)
    (r.job.cap r.before) (r.job.window_bounds r.before)
  have trace := NativePhysicalCalendar.decorate_run r.job.location rows template id id r.before.next
    (r.job.initial r.before) rfl
  have mapIdentity : NativePhysicalCalendar.liftReading (id : MarkTree.Site r.job.tree → _) id = id := by
    funext q
    cases q
    rfl
  have empty : (r.job.initial r.before).samples = [] := rfl
  let completed := NativeSchedule.run (NativePhysicalCalendar.decorate r.job.location rows template id id)
    r.before.next (r.job.initial r.before)
  have listEq : completed.1.samples.map Sample.reading = completed.2.reverse := by
    simpa only [mapIdentity,List.map_id_fun,id_eq,empty,List.map_nil,List.append_nil] using trace.2
  have actual : r.result = completed := executed_result rows seeds jobs b r opened
  have archived : o.reading ∈ r.samples.map Sample.reading := List.mem_map.mpr ⟨o,sampled,rfl⟩
  change o.reading ∈ r.result.1.samples.map Sample.reading at archived
  rw [actual,listEq] at archived
  change o.reading ∈ r.result.2
  rw [actual]
  exact List.mem_reverse.mp archived

/-- A real written I seed from a strictly earlier root is already covered
in every pre-passive sample of the later opened root. The proof uses the
actual writer row, ordered entry books, and min-only writes. -/
theorem cross_root (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (ordered : jobs.Pairwise (fun x y => x.id < y.id)) (source : T)
    (early late : Executed A T)
    (earlier : early ∈ (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).opened)
    (later : late ∈ (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).opened)
    (forward : early.job.id < late.job.id)
    (sender : Sample A T early.job.tree) (sent : sender ∈ early.samples)
    (q : T) (d : ℝ≥0) (written : DirectReceipts.Written rows (sender.reading.event,sender.snapshot) q .receipt d) :
    ∀ o ∈ late.samples, RawRetirement.Covers (o.before.bank.raw q) d := by
  let b : Book A T := GraphForest.initial source
  have durable := samples_in_book (executed_chain rows seeds jobs b early earlier) (fun _ h => by contradiction) sender sent
  have prior := ordered_extension rows seeds jobs ordered b early earlier late later forward
  have history := entry_history rows seeds jobs b (no_samples rows source) late later
  have life := history.delivered (sender.reading.event,sender.snapshot)
    (prior.sample _ durable) q .receipt d written
  exact before_covers (executed_chain rows seeds jobs b late later) q d life (fun _ h => by contradiction)

/-- Within one native root, the exact writer cut excludes the paid I
price at the writer. Chronological inclusion forces any actual sample
which admits that price to occur later. The raw write is therefore
present in the receiver's pre-passive bank as well. -/
theorem same_root (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (source : T) (run : Executed A T) (opened : run ∈ (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).opened)
    (sender read : Sample A T run.job.tree) (sent : sender ∈ run.samples) (observed : read ∈ run.samples)
    (q : T) (d : ℝ≥0) (written : DirectReceipts.Written rows (sender.reading.event,sender.snapshot) q .receipt d)
    (home : run.job.location.ports.ticketRoot q = run.job.id)
    (distinct : sender.reading.address ≠ run.job.location.address (run.job.location.ports.ticket q))
    (paid : sender.reading.event.key + barrier sender.reading.address
      (run.job.location.address (run.job.location.ports.ticket q)) ≤ run.job.location.ports.adjust q d)
    (due : NativePassiveReceipts.admits run.job.location read q d) :
    RawRetirement.Covers (read.before.bank.raw q) d := by
  let b : Book A T := GraphForest.initial source
  let loc := run.job.location
  let destination := loc.address (loc.ports.ticket q)
  let plan := NativePhysicalCalendar.compile loc rows (run.job.layout run.before) (run.job.opening run.before)
    (run.job.cap run.before) (run.job.window_bounds run.before)
  let start := run.job.initial run.before
  have actual := executed_result rows seeds jobs b run opened
  have ws := reading_archived rows seeds jobs b run opened sender sent
  have rs := reading_archived rows seeds jobs b run opened read observed
  change sender.reading ∈ run.result.2 at ws
  change read.reading ∈ run.result.2 at rs
  rw [actual] at ws rs
  have ordered : sender.reading.event.serial < read.reading.event.serial := by
    by_contra! backward
    have valid := NativeSchedule.positioned plan run.before.next start sender.reading ws
    have excluded := NativePhysicalCalendar.reading_writer_excluded valid destination distinct
    have admitted : (read.reading.cut destination).Admits (loc.ports.adjust q d) := by
      classical
      unfold NativePassiveReceipts.admits ClosedPhysicalRoot.gate at due
      rcases of_decide_eq_true due with before | ⟨_,now⟩
      · exact False.elim ((Nat.ne_of_lt before) home)
      · exact now
    have inclusion := NativeChronology.cut_included plan run.before.next start destination rs ws backward
    exact excluded ((sender.reading.cut destination).downward paid (inclusion admitted))
  have chronicles := executed_chain rows seeds jobs b run opened
  have prior := entry_history rows seeds jobs b (no_samples rows source) run opened
  have prefixes := chain_earlier chronicles ⟨prior,fun _ h => by contradiction,fun _ h => by contradiction⟩
  exact prefixes.2.2 read observed (sender.reading.event,sender.snapshot)
    (samples_in_book chronicles (fun _ h => by contradiction) sender sent) ordered q d written

private theorem one_opened_root (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (ordered : jobs.Pairwise (fun a b => a.id < b.id)) (b : Book A T) :
    ∀ x ∈ (NativeRootForest.run rows seeds jobs b).opened, ∀ y ∈ (NativeRootForest.run rows seeds jobs b).opened,
      x.job.id = y.job.id → x = y := by
  induction jobs generalizing b with
  | nil => simp [NativeRootForest.run]
  | cons job rest ih =>
    unfold NativeRootForest.run
    split
    · intro x hx y hy same
      rcases List.mem_cons.mp hx with rfl | laterX
      · rcases List.mem_cons.mp hy with rfl | laterY
        · rfl
        · have named := (NativeRootForest.entered rows seeds rest (job.run rows b).after y laterY).1
          exact False.elim (Nat.ne_of_lt ((List.pairwise_cons.mp ordered).1 _ named) same)
      · rcases List.mem_cons.mp hy with rfl | laterY
        · have named := (NativeRootForest.entered rows seeds rest (job.run rows b).after x laterX).1
          exact False.elim (Nat.ne_of_lt ((List.pairwise_cons.mp ordered).1 _ named) same.symm)
        · exact ih ordered.tail _ x laterX y laterY same
    · exact ih ordered.tail b

section Roles

open NativeRoles (Address)
open NativeSelectedPaths (Context Seen hard entry)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {geometry : HardeningPipeline.Geometry es p}

/-- An actual forward I write supplies the entry part of Program.Paid at
every admitting callback in the forest. Earlier roots cannot admit that
I ticket, and all later reads see the write. -/
theorem forward_entry (C : Context geometry) {a : Address n} (sender : Seen C a) (v : Fin n) (d : ℝ≥0)
    (written : DirectReceipts.Written C.rows sender.record (entry v) .receipt d)
    (forward : C.placed.root a < C.placed.root (entry v))
    (r : Executed (Address n) (Address n)) (opened : r ∈ C.run.opened)
    (o : Sample (Address n) (Address n) r.job.tree) (selected : o ∈ r.samples)
    (due : NativePassiveReceipts.admits r.job.location o (entry v) d) :
    RawRetirement.Covers (o.before.bank.raw (entry v)) d := by
  have placed := (NativeRootForest.entered C.rows C.seeds C.jobs (NativeSelectedPaths.initial (s := s)) r opened).1
  obtain ⟨bottom,ports⟩ := C.ports r.job placed
  have reached : C.placed.root (entry v) ≤ r.job.id := by
    classical
    unfold NativePassiveReceipts.admits ClosedPhysicalRoot.gate at due
    rcases of_decide_eq_true due with before | ⟨same,_⟩
    · rw [ports] at before
      exact before.le
    · rw [ports] at same
      exact same.le
  have entered : sender.rootRun.job.id < r.job.id := sender.home.trans_lt (forward.trans_le reached)
  exact cross_root C.rows C.seeds C.jobs C.ordered (hard s) sender.rootRun r sender.opened opened entered
    sender.sample sender.archived (entry v) d written o selected

/-- The compiled exterior bank comes with a separate raw I receipt.
Its original row and actual exact donor are both certified here. -/
theorem registered_entry (C : Context geometry) {x y : Fin n} {d : ℝ≥0}
    (writer : NativeExteriorWriters.Writer C x d) (i : Fin m)
    (edge : OriginalOutput.Incident (NativeSelectedPaths.graph es) i x ((HardeningPipeline.edges es).get i).weight y)
    (outside : NativeRoles.Boundary (NativeRoles.table geometry) x y)
    (soft : ((NativeRoles.table geometry).get y).hard = false)
    (eligible : NativeExteriorWriters.Eligible writer y ((HardeningPipeline.edges es).get i).weight) :
    DirectReceipts.Written C.rows writer.seen.record (entry y) .receipt (d+((HardeningPipeline.edges es).get i).weight) := by
  let edges := HardeningPipeline.edges es
  let cache := NativeRoles.table geometry
  let op := NativeRoles.attach edges i x y edge writer.source ⟨.entry,.write .receipt⟩
  have selected := (NativeRoles.exterior_soft_slots cache C.factor i x y edge outside soft eligible).1
  have stored : op ∈ NativeRoles.operations edges cache C.factor :=
    NativeRoles.directed_mem_operations cache C.factor i edge selected
  let raw : PhysicalBusiness.Row (NativeSelectedPaths.graph es) Address.site op.tail :=
    .physical (entry y) i _ edge .receipt
  have named : ∃ donor, let batch : PhysicalBusiness.Batch (NativeSelectedPaths.graph es) Address.site := ⟨op.tail,donor,[raw]⟩
      op.batch cache C.placed C.ready = some batch ∧
        ExteriorWrites.FixedSource batch writer.seen.record.1 writer.seen.record.2 d := by
    rcases writer.raw with ⟨kind,price⟩ | ⟨kind,price⟩
    · refine ⟨.direct (Address.index ⟨x,writer.clock⟩).val,?_ ,?_⟩
      · simp only [op,NativeRoles.Operation.batch,NativeRoles.attach,kind]
        rfl
      · exact ExteriorWrites.direct_source _ _ _ _
          (congrArg PhysicalBusiness.Donor.direct writer.seen.address.symm) price
    · refine ⟨.terminal (Address.index ⟨x,writer.clock⟩).val,?_ ,?_⟩
      · simp only [op,NativeRoles.Operation.batch,NativeRoles.attach,kind]
        rfl
      · exact ExteriorWrites.terminal_source _ _ _ _
          (congrArg PhysicalBusiness.Donor.terminal writer.seen.address.symm) price
  obtain ⟨donor,made,fixed⟩ := named
  let batch : PhysicalBusiness.Batch (NativeSelectedPaths.graph es) Address.site := ⟨op.tail,donor,[raw]⟩
  have installed : batch ∈ C.rows.batches := by
    change batch ∈ (NativeRoles.operations edges cache C.factor).filterMap _ ++ _
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨op,stored,made⟩)
  exact ⟨batch,installed,d,fixed,i,_,edge,List.mem_singleton_self _,rfl⟩

private theorem admitting_root (C : Context geometry) (q : Address n) (d : ℝ≥0)
    (r : Executed (Address n) (Address n)) (opened : r ∈ C.run.opened)
    (o : Sample (Address n) (Address n) r.job.tree) (due : NativePassiveReceipts.admits r.job.location o q d) :
    C.placed.root q ≤ r.job.id := by
  have job := (NativeRootForest.entered C.rows C.seeds C.jobs (NativeSelectedPaths.initial (s := s)) r opened).1
  obtain ⟨bottom,ports⟩ := C.ports r.job job
  classical
  unfold NativePassiveReceipts.admits ClosedPhysicalRoot.gate at due
  rcases of_decide_eq_true due with before | ⟨same,_⟩
  · rw [ports] at before
    exact before.le
  · rw [ports] at same
    exact same.le

/-- A same-root I write releases its seed at every admitting callback.
Its own root uses typed cut exclusion. Later roots use the persisted
physical write, and earlier roots cannot admit the ticket. -/
theorem same_root_entry (C : Context geometry) {a : Address n} (sender : Seen C a) (v : Fin n) (d : ℝ≥0)
    (written : DirectReceipts.Written C.rows sender.record (entry v) .receipt d)
    (sameRoot : C.placed.root a = C.placed.root (entry v))
    (distinct : let loc := sender.rootRun.job.location
      sender.sample.reading.address ≠ loc.address (loc.ports.ticket (entry v)))
    (paid : let loc := sender.rootRun.job.location
      sender.sample.reading.event.key + barrier sender.sample.reading.address (loc.address (loc.ports.ticket (entry v))) ≤
        loc.ports.adjust (entry v) d)
    (r : Executed (Address n) (Address n)) (opened : r ∈ C.run.opened)
    (o : Sample (Address n) (Address n) r.job.tree) (selected : o ∈ r.samples)
    (due : NativePassiveReceipts.admits r.job.location o (entry v) d) :
    RawRetirement.Covers (o.before.bank.raw (entry v)) d := by
  have rootEq := sender.home.trans sameRoot
  have reached := rootEq.trans_le (admitting_root C (entry v) d r opened o due)
  rcases eq_or_lt_of_le reached with equal | later
  · have actual := one_opened_root C.rows C.seeds C.jobs C.ordered (NativeSelectedPaths.initial (s := s))
      sender.rootRun sender.opened r opened equal
    subst r
    have installed := (NativeRootForest.entered C.rows C.seeds C.jobs (NativeSelectedPaths.initial (s := s))
      sender.rootRun sender.opened).1
    obtain ⟨bottom,ports⟩ := C.ports sender.rootRun.job installed
    have home : sender.rootRun.job.location.ports.ticketRoot (entry v) = sender.rootRun.job.id := by
      rw [ports]
      exact rootEq.symm
    exact same_root C.rows C.seeds C.jobs (hard s) sender.rootRun sender.opened sender.sample o
      sender.archived selected (entry v) d written home distinct paid due
  · exact cross_root C.rows C.seeds C.jobs C.ordered (hard s) sender.rootRun r sender.opened opened later
      sender.sample sender.archived (entry v) d written o selected

/-- Root placement or the actual same-root writer cut justifies entry
release. The same-root case keeps the directed barrier and distinct typed
ticket address explicit. -/
inductive EntryPlacement (C : Context geometry) {a : Address n} (sender : Seen C a) (v : Fin n) (d : ℝ≥0) : Prop
  | laterRoot (forward : C.placed.root a < C.placed.root (entry v))
  | sameRoot (home : C.placed.root a = C.placed.root (entry v))
      (distinct : let loc := sender.rootRun.job.location
        sender.sample.reading.address ≠ loc.address (loc.ports.ticket (entry v)))
      (paid : let loc := sender.rootRun.job.location
        sender.sample.reading.event.key + barrier sender.sample.reading.address (loc.address (loc.ports.ticket (entry v))) ≤
          loc.ports.adjust (entry v) d)

/-- For a placed I seed, each actual snapshot satisfies the complete
paid-cut premise once the registered predecessor inequalities are
available. The entry-payment field is obtained from the genuine
exterior writer, not an independently stipulated tentative value. -/
theorem paid (C : Context geometry) {a : Address n} (sender : Seen C a)
    {start : Fin n} {body : Fin geometry.bodyCount}
    (entrySite : NativeBodyPaths.BodySite geometry body start)
    (dist : Fin n → ℝ≥0) (metric : ∀ x, OriginalOutput.IsDistance (NativeSelectedPaths.graph es) s x (dist x))
    (written : DirectReceipts.Written C.rows sender.record (entry start) .receipt (dist start))
    (release : EntryPlacement C sender start (dist start))
    (nonnegative : ∀ job ∈ C.jobs, ProxyCalendar.ObservedForest.Nonnegative job.tree)
    (inequalities : ∀ job ∈ C.jobs, ∀ {x w y}, NativeBodyPaths.Leg geometry body x w y →
      let loc := job.location
      loc.ports.ticketRoot x < loc.ports.ticketRoot y ∨
        (loc.ports.ticketRoot x = loc.ports.ticketRoot y ∧
          loc.ports.adjust x (dist x.site) + barrier (loc.address (loc.ports.ticket x))
            (loc.address (loc.ports.ticket y)) ≤ loc.ports.adjust y (dist y.site))) :
    ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, (NativePassiveReceipts.bodyProgram C entrySite dist metric).Paid
      r.job.location o := by
  intro r opened o selected
  refine ⟨?_,?_⟩
  · intro q tied due _
    change q = entry start at tied
    subst q
    cases release with
    | laterRoot forward => exact forward_entry C sender start (dist start) written forward r opened o selected due
    | sameRoot home distinct bound =>
      exact same_root_entry C sender start (dist start) written home distinct bound r opened o selected due
  · intro x y w leg due
    let init : Book (Address n) (Address n) := NativeSelectedPaths.initial (s := s)
    have known := (NativeRootForest.entered C.rows C.seeds C.jobs init r opened).1
    let plan := NativePhysicalCalendar.compile r.job.location C.rows (r.job.layout r.before)
      (r.job.opening r.before) (r.job.cap r.before) (r.job.window_bounds r.before)
    have reading := reading_archived C.rows C.seeds C.jobs init r opened o selected
    have actual := executed_result C.rows C.seeds C.jobs init r opened
    change o.reading ∈ r.result.2 at reading
    rw [actual] at reading
    have position := NativeSchedule.positioned plan r.before.next (r.job.initial r.before) o.reading reading
    exact NativePhysicalCalendar.gate_predecessor r.job.location (nonnegative r.job known) position
      (inequalities r.job known leg) due

/-- A later-root write closes all selected raw leg obligations once the
native geometric predecessor inequalities are paid. -/
theorem paid_forward (C : Context geometry) {a : Address n} (sender : Seen C a)
    {start : Fin n} {body : Fin geometry.bodyCount}
    (entrySite : NativeBodyPaths.BodySite geometry body start)
    (dist : Fin n → ℝ≥0) (metric : ∀ x, OriginalOutput.IsDistance (NativeSelectedPaths.graph es) s x (dist x))
    (written : DirectReceipts.Written C.rows sender.record (entry start) .receipt (dist start))
    (forward : C.placed.root a < C.placed.root (entry start))
    (nonnegative : ∀ job ∈ C.jobs, ProxyCalendar.ObservedForest.Nonnegative job.tree)
    (inequalities : ∀ job ∈ C.jobs, ∀ {x w y}, NativeBodyPaths.Leg geometry body x w y →
      let loc := job.location
      loc.ports.ticketRoot x < loc.ports.ticketRoot y ∨
        (loc.ports.ticketRoot x = loc.ports.ticketRoot y ∧
          loc.ports.adjust x (dist x.site) + barrier (loc.address (loc.ports.ticket x))
            (loc.address (loc.ports.ticket y)) ≤ loc.ports.adjust y (dist y.site))) :
    ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, (NativePassiveReceipts.bodyProgram C entrySite dist metric).Paid
      r.job.location o :=
  paid C sender entrySite dist metric written (.laterRoot forward) nonnegative inequalities

/-- A same-root write closes the same obligations when the writer is
excluded by the actual native cut at the I addressing site. -/
theorem paid_same_root (C : Context geometry) {a : Address n} (sender : Seen C a)
    {start : Fin n} {body : Fin geometry.bodyCount}
    (entrySite : NativeBodyPaths.BodySite geometry body start)
    (dist : Fin n → ℝ≥0) (metric : ∀ x, OriginalOutput.IsDistance (NativeSelectedPaths.graph es) s x (dist x))
    (written : DirectReceipts.Written C.rows sender.record (entry start) .receipt (dist start))
    (home : C.placed.root a = C.placed.root (entry start))
    (distinct : let loc := sender.rootRun.job.location
      sender.sample.reading.address ≠ loc.address (loc.ports.ticket (entry start)))
    (bound : let loc := sender.rootRun.job.location
      sender.sample.reading.event.key + barrier sender.sample.reading.address (loc.address (loc.ports.ticket (entry start))) ≤
        loc.ports.adjust (entry start) (dist start))
    (nonnegative : ∀ job ∈ C.jobs, ProxyCalendar.ObservedForest.Nonnegative job.tree)
    (inequalities : ∀ job ∈ C.jobs, ∀ {x w y}, NativeBodyPaths.Leg geometry body x w y →
      let loc := job.location
      loc.ports.ticketRoot x < loc.ports.ticketRoot y ∨
        (loc.ports.ticketRoot x = loc.ports.ticketRoot y ∧
          loc.ports.adjust x (dist x.site) + barrier (loc.address (loc.ports.ticket x))
            (loc.address (loc.ports.ticket y)) ≤ loc.ports.adjust y (dist y.site))) :
    ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, (NativePassiveReceipts.bodyProgram C entrySite dist metric).Paid
      r.job.location o :=
  paid C sender entrySite dist metric written (.sameRoot home distinct bound) nonnegative inequalities

/-- The actual writer of a body's exterior I seed and the paid placement
inequalities suffice to mature a chosen terminal. The resulting donor
retains the same actual callback and its own distinct passive clone. -/
theorem realized_terminal (C : Context geometry) {x start v : Fin n} {z a b : ℝ≥0}
    (writer : NativeExteriorWriters.Writer C x z) (i : Fin m)
    (edge : OriginalOutput.Incident (NativeSelectedPaths.graph es) i x ((HardeningPipeline.edges es).get i).weight start)
    (outside : NativeRoles.Boundary (NativeRoles.table geometry) x start)
    (soft : ((NativeRoles.table geometry).get start).hard = false)
    (eligible : NativeExteriorWriters.Eligible writer start ((HardeningPipeline.edges es).get i).weight)
    {body : Fin geometry.bodyCount} (entrySite : NativeBodyPaths.BodySite geometry body start)
    (dist : Fin n → ℝ≥0) (metric : ∀ x, OriginalOutput.IsDistance (NativeSelectedPaths.graph es) s x (dist x))
    (tight : z+((HardeningPipeline.edges es).get i).weight = dist start)
    (release : EntryPlacement C writer.seen start (dist start))
    (nonnegative : ∀ job ∈ C.jobs, ProxyCalendar.ObservedForest.Nonnegative job.tree)
    (inequalities : ∀ job ∈ C.jobs, ∀ {x w y}, NativeBodyPaths.Leg geometry body x w y →
      let loc := job.location
      loc.ports.ticketRoot x < loc.ports.ticketRoot y ∨
        (loc.ports.ticketRoot x = loc.ports.ticketRoot y ∧
          loc.ports.adjust x (dist x.site) + barrier (loc.address (loc.ports.ticket x))
            (loc.address (loc.ports.ticket y)) ≤ loc.ports.adjust y (dist y.site)))
    (entered : OriginalOutput.OriginalWalk (NativeSelectedPaths.graph es) s start a)
    (walk : NativeBodyPaths.BodyWalk geometry body start v b) (nonempty : 0 < b)
    (shortest : OriginalOutput.IsDistance (NativeSelectedPaths.graph es) s v (a+b))
    {clock clone : NativeRoles.Role} (terminal : NativeBodyPaths.IsTerminalClone clone) (seen : Seen C ⟨v,clock⟩)
    (due : let loc := seen.rootRun.job.location
      let q : Address n := ⟨v,clone⟩
      loc.ports.ticketRoot q < loc.ports.root ∨
        (loc.ports.ticketRoot q = loc.ports.root ∧
          loc.ports.adjust q (dist v) + barrier (loc.address (loc.ports.ticket q)) seen.sample.reading.address ≤
            seen.sample.reading.event.key)) :
    ∃ donor : NativeExteriorWriters.Writer C v (a+b),
      donor.clock = clock ∧ donor.source = ⟨clone,.terminal ⟨v,clock⟩⟩ ∧ donor.seen.record = seen.record := by
  have recorded := registered_entry C writer i edge outside soft eligible
  rw [tight] at recorded
  have payments := paid C writer.seen entrySite dist metric recorded release nonnegative inequalities
  let init : Book (Address n) (Address n) := NativeSelectedPaths.initial (s := s)
  let r := seen.rootRun
  let plan := NativePhysicalCalendar.compile r.job.location C.rows (r.job.layout r.before)
    (r.job.opening r.before) (r.job.cap r.before) (r.job.window_bounds r.before)
  have read := reading_archived C.rows C.seeds C.jobs init r seen.opened seen.sample seen.archived
  have actual := executed_result C.rows C.seeds C.jobs init r seen.opened
  change seen.sample.reading ∈ r.result.2 at read
  rw [actual] at read
  have position := NativeSchedule.positioned plan r.before.next (r.job.initial r.before) seen.sample.reading read
  have matured := NativePassiveReceipts.terminal_exact C entrySite dist metric entered walk nonempty shortest terminal seen
    payments (NativePhysicalCalendar.gate_deadline r.job.location position due)
  exact ⟨NativeExteriorWriters.Writer.terminal seen clone matured,rfl,rfl,rfl⟩

end Roles

end UndirectedSSSP.NativeEntryRelease
