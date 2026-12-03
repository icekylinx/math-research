import NativeRoleRetirement
import NativeBodyPaths
import NativeSelectedPaths

/-! Verify protected dependencies on actual callback samples. Prior
exact retirements are maintained across the native execution. -/

noncomputable section

namespace UndirectedSSSP.NativePassiveReceipts

open scoped NNReal
open NativeCuts (Clock Cut)
open NativeSchedule (Plan)
open ClosedPhysicalRoot (Book)
open PhysicalBusiness (Body GraphRows Sound)
open NativePhysicalCalendar (Addressing State Sample)
open NativeRoleRetirement (Relaxed)
open NativeRootForest (Job Executed)
open RawRetirement (Protected ReadyState Covers)
open MarkTree (Site)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V} {src : V}

structure Program (rows : GraphRows g point) (source : V) where
  seed : T → Prop
  leg : T → ℝ≥0 → T → Prop
  truth : T → ℝ≥0
  metric : ∀ t, OriginalOutput.IsDistance g source (point t) (truth t)
  covered : ∀ t, Protected seed leg t → t∈rows.tickets
  installed : ∀ {x y w}, leg x w y → (y,w)∈rows.internal x
  tight : ∀ {x y w}, leg x w y → truth x+w=truth y

variable {rows : GraphRows g point}

def Program.exact (p : Program rows src) (body : Body T) : Prop :=
  ∀ {x z}, Protected p.seed p.leg x → body.bank.done x = some z → z = p.truth x

def Program.Good (p : Program rows src) (body : Body T) : Prop :=
  Sound g src point body ∧ Relaxed rows.internal body.bank ∧ p.exact body

def admits {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (o : Sample A T tree)
    (t : T) (z : ℝ≥0) : Prop :=
  ClosedPhysicalRoot.gate loc.ports (NativePhysicalCalendar.cutsFor loc o.reading.cut) o.reading.event t z = true


instance {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (o : Sample A T tree) (t : T) (z : ℝ≥0) :
    Decidable (admits loc o t z) := inferInstanceAs (Decidable (_ = true))

/-- A local deadline refers to the recorded input bank and inherited cut
of a concrete callback. -/
structure Program.Paid (p : Program rows src) {tree : MarkTree.Tree ℝ}
    (loc : Addressing A T tree) (o : Sample A T tree) : Prop where
  entry : ∀ {x}, p.seed x → admits loc o x (p.truth x) → o.before.bank.done x = none →
    Covers (o.before.bank.raw x) (p.truth x)
  predecessors : ∀ {x y w}, p.leg x w y → admits loc o y (p.truth y) → admits loc o x (p.truth x)

def Program.Complete (p : Program rows src) {tree : MarkTree.Tree ℝ}
    (loc : Addressing A T tree) (o : Sample A T tree) : Prop :=
  p.exact o.snapshot ∧ ∀ x, Protected p.seed p.leg x → admits loc o x (p.truth x) →
    o.snapshot.bank.done x = some (p.truth x)

omit [DecidableEq T] in
private theorem Program.bellman (p : Program rows src) (x y : T) (w : ℝ≥0)
    (row : (y,w)∈rows.internal x) : p.truth y ≤ p.truth x+w := by
  obtain ⟨id,edge⟩ := rows.actual x y w row
  exact (p.metric y).2 _ ((p.metric x).1.snoc edge trivial)

def snapshot {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows g point)
    (site : Site tree) (a : A) (cuts : Site tree → Cut ℝ) (f : ProxyCalendar.Fire) (st : State A T tree) :
    Sample A T tree :=
  let event := ClosedPhysicalRoot.event loc.ports a f.key st.book.next
  ⟨a,⟨event,site,cuts⟩,st.book.physical,
    rows.passive (ClosedPhysicalRoot.gate loc.ports (NativePhysicalCalendar.cutsFor loc cuts))
      event st.book.physical⟩

private theorem act_samples {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows g point)
    (site : Site tree) (a : A) (cuts : Site tree → Cut ℝ) (f : ProxyCalendar.Fire) (st : State A T tree) :
    (NativePhysicalCalendar.act loc rows site a cuts f st).samples =
      snapshot loc rows site a cuts f st :: st.samples := rfl

private theorem callback (p : Program rows src) {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree)
    (adjust : ∀ x, Monotone (loc.ports.adjust x))
    (site : Site tree) (a : A) (cuts : Site tree → Cut ℝ) (f : ProxyCalendar.Fire) (st : State A T tree)
    (previous : p.Good st.book.physical) (paid : p.Paid loc (snapshot loc rows site a cuts f st)) :
    p.Good (NativePhysicalCalendar.act loc rows site a cuts f st).book.physical ∧
      p.Complete loc (snapshot loc rows site a cuts f st) := by
  classical
  let c := ClosedPhysicalRoot.event loc.ports a f.key st.book.next
  let cut := NativePhysicalCalendar.cutsFor loc cuts
  let o := snapshot loc rows site a cuts f st
  have downward : ∀ {x : T} {w z : ℝ≥0}, w≤z → admits loc o x z → admits loc o x w := by
    intro x w z le entered
    unfold admits ClosedPhysicalRoot.gate at entered ⊢
    rcases of_decide_eq_true entered with prior | localAdmission
    · exact decide_eq_true (.inl prior)
    · exact decide_eq_true (.inr ⟨localAdmission.1,
        (cut (loc.ports.ticket x)).downward (adjust x le) localAdmission.2⟩)
  have prepared : ReadyState st.book.physical.bank p.seed p.leg p.truth (admits loc o) :=
    ⟨fun found => (p.metric _).2 _ (previous.1.1.1 _ _ found),
      previous.2.2,paid.entry,fun edge retired _ => previous.2.1 _ _ _ _ (p.installed edge) retired,
      p.tight,paid.predecessors,downward⟩
  have raw : p.Complete loc o := by
    have step := RawRetirement.callback_exact (fun a b => le_antisymm a b) rows.tickets p.covered
      rows.internal p.installed p.bellman prepared
    exact ⟨step.1,fun _ => step.2⟩
  have sound := rows.sound (ClosedPhysicalRoot.gate loc.ports cut) (fun _ y => cut (loc.ports.destination y))
    c st.book.physical previous.1
  have frozen := ReadyItems.business_frozen c o.snapshot (fun y => cut (loc.ports.destination y))
    rows.batches (o.snapshot,[])
  rw [NativePhysicalCalendar.act_book]
  refine ⟨⟨sound,(NativeRoleRetirement.callback_relaxed loc.ports rows cut a f.key st.book previous.2.1).1,?_⟩,raw⟩
  intro x z path done
  change (rows.deliver c (fun y => cut (loc.ports.destination y)) o.snapshot).1.bank.done x = some z at done
  rw [show (rows.deliver c (fun y => cut (loc.ports.destination y)) o.snapshot).1.bank.done =
    o.snapshot.bank.done from frozen] at done
  exact raw.1 path done

/-- Record the actual transition, including the inputs to its logged
physical observation. -/
def Committed {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows g point)
    (st : State A T tree) (f : ProxyCalendar.Fire) (next : State A T tree) : Prop :=
  ∃ site a cuts, next = NativePhysicalCalendar.act loc rows site a cuts f st

private theorem committed {full tree : MarkTree.Tree ℝ} (loc : Addressing A T full)
    (rows : GraphRows g point) {lo hi} (plan : Plan (State A T full) tree lo hi)
    (embed : Site tree → Site full) (cuts : (Site tree → Cut ℝ) → Site full → Cut ℝ) :
    ScalarExecution.Licensed (Committed loc rows) (NativePhysicalCalendar.decorate loc rows plan embed cuts) := by
  induction plan with
  | skip => trivial
  | choose _ _ ih => exact fun s => ih s embed cuts
  | @leaf m lo hi bounds template =>
    cases chosen : loc.handle (embed (.vertex m)) with
    | none => simp [NativePhysicalCalendar.decorate,chosen,ScalarExecution.Licensed]
    | some handle =>
      simp only [NativePhysicalCalendar.decorate,chosen,ScalarExecution.Licensed,ScalarExecution.SoundAction]
      intro _ _ _ _
      exact ⟨_,_,_,rfl⟩
  | cell _ _ _ left right => exact ⟨left _ _,right _ _⟩
  | within _ _ _ ih => exact ih embed cuts
  | next _ _ _ first later => exact ⟨first embed cuts,later embed cuts⟩

private theorem chain_retains {tree : MarkTree.Tree ℝ} {loc : Addressing A T tree}
    {first last : State A T tree} {serial : Nat} {trace : List ProxyCalendar.Fire}
    (chain : ScalarExecution.Chain (Committed loc rows) serial first trace last) :
    first.samples ⊆ last.samples := by
  induction chain with
  | nil => exact List.Subset.refl _
  | cons _ step _ ih =>
    obtain ⟨site,a,cuts,rfl⟩ := step
    exact fun _ member => ih (List.mem_cons_of_mem _ member)

private theorem chain_checked (p : Program rows src) {tree : MarkTree.Tree ℝ} {loc : Addressing A T tree}
    (adjust : ∀ x, Monotone (loc.ports.adjust x))
    {first last : State A T tree} {serial : Nat} {trace : List ProxyCalendar.Fire}
    (chain : ScalarExecution.Chain (Committed loc rows) serial first trace last)
    (previous : p.Good first.book.physical)
    (checked : ∀ o ∈ last.samples, p.Paid loc o)
    (earlier : ∀ o ∈ first.samples, p.Complete loc o) :
    p.Good last.book.physical ∧ ∀ o ∈ last.samples, p.Complete loc o := by
  induction chain with
  | nil => exact ⟨previous,earlier⟩
  | @cons n start middle last f tail serial step rest ih =>
    obtain ⟨site,a,cuts,rfl⟩ := step
    have inStep := act_samples loc rows site a cuts f start
    let o := snapshot loc rows site a cuts f start
    have hit := callback p loc adjust site a cuts f _ previous
      (checked o (chain_retains rest (inStep.symm ▸ List.mem_cons_self)))
    apply ih hit.1 checked
    intro read found
    rcases List.mem_cons.mp (inStep ▸ found) with rfl | tail
    · exact hit.2
    · exact earlier _ tail

/-- The exact state transitions of the compiled job, in its native serial
order, retain the original input bank for each callback. -/
theorem job_committed (job : Job A T) (rows : GraphRows g point) (book : Book A T) :
    ScalarExecution.Chain (Committed job.location rows) book.next (job.initial book)
      ((job.run rows book).readings.map NativeSchedule.Reading.event) (job.run rows book).result.1 := by
  let template := NativeSchedule.compile (job.layout book) (job.opening book) (job.cap book) (job.window_bounds book)
  let decorated := NativePhysicalCalendar.decorate job.location rows template id id
  exact ScalarExecution.executed (Committed job.location rows) decorated
    (committed job.location rows template id id) book.next (job.initial book)

theorem job_exact (p : Program rows src) (job : Job A T) (book : Book A T)
    (adjust : ∀ x, Monotone (job.location.ports.adjust x)) (previous : p.Good book.physical)
    (checked : ∀ o ∈ (job.run rows book).samples, p.Paid job.location o) :
    p.Good (job.run rows book).after.physical ∧
      ∀ o ∈ (job.run rows book).samples, p.Complete job.location o :=
  chain_checked p adjust (job_committed job rows book) previous checked (fun _ h => by contradiction)

/-- A paid cut closes the protected prefix. All earlier retirements
of its tickets are proved exact by the same native forest induction. -/
theorem forest_exact (p : Program rows src) (seeds : List Nat) (jobs : List (Job A T))
    (book : Book A T) (previous : p.Good book.physical)
    (adjust : ∀ job ∈ jobs, ∀ x, Monotone (job.location.ports.adjust x))
    (checked : ∀ r ∈ (NativeRootForest.run rows seeds jobs book).opened,
      ∀ o ∈ r.samples, p.Paid r.job.location o) :
    p.Good (NativeRootForest.run rows seeds jobs book).book.physical ∧
      ∀ r ∈ (NativeRootForest.run rows seeds jobs book).opened,
        ∀ o ∈ r.samples, p.Complete r.job.location o := by
  induction jobs generalizing book with
  | nil => exact ⟨previous,fun _ h => by contradiction⟩
  | cons job tail ih =>
    unfold NativeRootForest.run at checked ⊢
    have later (r : Job A T) (member : r∈tail) := adjust r (List.mem_cons_of_mem _ member)
    by_cases opened : GraphForest.rootEnabled seeds book job.id = true <;>
      simp [opened] at checked ⊢
    · let done := job.run rows book
      have first := job_exact p job book (adjust job List.mem_cons_self) previous
        checked.1
      have rest := ih done.after first.1 later checked.2
      exact ⟨rest.1,first.2,rest.2⟩
    · exact ih book previous later checked

omit [DecidableEq A] in
theorem initial_good (p : Program rows src) (ticket : T) (source : point ticket = src) :
    p.Good (GraphForest.initial (A := A) ticket).physical :=
  ⟨PhysicalBusiness.initial_sound g src point ticket source,
    fun _ _ _ _ _ absent => by contradiction,fun _ absent => by contradiction⟩



/-- The recorded observation inherits the numerical interval and cut
map of its original leaf. -/
theorem job_sample_positioned (job : Job A T) (rows : GraphRows g point) (book : Book A T)
    {o : Sample A T job.tree} (seen : o ∈ (job.run rows book).samples) :
    NativeSchedule.Positioned (job.opening book) (job.cap book) o.reading := by
  let template := NativeSchedule.compile (job.layout book) (job.opening book) (job.cap book) (job.window_bounds book)
  let plan := NativePhysicalCalendar.decorate job.location rows template id id
  let out := NativeSchedule.run plan book.next (job.initial book)
  change o ∈ out.1.samples at seen
  have history := NativePhysicalCalendar.decorate_run job.location rows template id id book.next
    (job.initial book) rfl
  have eq : out.1.samples.map Sample.reading = out.2.reverse := by
    have pointwise : NativePhysicalCalendar.liftReading (id : Site job.tree → Site job.tree) id = id := by
      funext x
      cases x
      rfl
    have empty : (job.initial book).samples = [] := rfl
    simpa only [pointwise, List.map_id, empty, List.map_nil, List.append_nil] using history.2
  have listed : o.reading ∈ out.2 := by
    apply List.mem_reverse.mp
    rw [← eq]
    exact List.mem_map.mpr ⟨o,seen,rfl⟩
  exact NativeSchedule.positioned plan book.next (job.initial book) _ listed

omit [DecidableEq A] [DecidableEq T] in
/-- The geometric predecessor inequalities suffice on every actual cut.
Only the input entry is checked against the recorded prior bank. -/
theorem Program.paid_of_position (p : Program rows src) {tree : MarkTree.Tree ℝ}
    (loc : Addressing A T tree) (o : Sample A T tree) {lo : ℝ} {hi : Cut ℝ}
    (nonnegative : ProxyCalendar.ObservedForest.Nonnegative tree)
    (positioned : NativeSchedule.Positioned lo hi o.reading)
    (entry : ∀ {x}, p.seed x → admits loc o x (p.truth x) → o.before.bank.done x = none →
      Covers (o.before.bank.raw x) (p.truth x))
    (geometry : ∀ {x y w}, p.leg x w y →
      loc.ports.ticketRoot x < loc.ports.ticketRoot y ∨
        (loc.ports.ticketRoot x = loc.ports.ticketRoot y ∧
          loc.ports.adjust x (p.truth x) + ProxyCalendar.ObservedForest.barrier
            (loc.address (loc.ports.ticket x)) (loc.address (loc.ports.ticket y))
              ≤ loc.ports.adjust y (p.truth y))) :
    p.Paid loc o :=
  ⟨entry,fun leg later => NativePhysicalCalendar.gate_predecessor loc nonnegative positioned (geometry leg) later⟩

section Body

open OriginalOutput (IsDistance OriginalWalk)
open NativeRoles (Address Role)
open NativeSelectedPaths (Context Seen)
open NativeBodyPaths (BodySite BodyWalk Leg Seed IsTerminalClone graph)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {prepared : OriginalMarks.Prepared es s k} {geometry : HardeningPipeline.Geometry es prepared}

/-- The selected tight body path uses the actual I/J/terminal slots and
their original physical rows. -/
def bodyProgram (C : Context geometry) {j : Fin geometry.bodyCount} {start : Fin n}
    (entrySite : BodySite geometry j start) (dist : Fin n → ℝ≥0)
    (metric : ∀ x, IsDistance (graph es) s x (dist x)) : Program C.rows s where
  seed := Seed start
  leg := Leg geometry j
  truth := fun a => dist a.site
  metric := fun t => metric t.site
  covered := fun _ path => NativeBodyPaths.represented entrySite path
  installed := fun edge => edge.registered C.factor C.placed C.ready
  tight := by
    intro x y w edge
    obtain ⟨d,atTail,atHead⟩ := edge.2.2.2.2.2
    have tail : dist x.site = d := le_antisymm ((metric x.site).2 _ atTail.1) (atTail.2 _ (metric x.site).1)
    have head : dist y.site = d+w := le_antisymm ((metric y.site).2 _ atHead.1) (atHead.2 _ (metric y.site).1)
    rw [tail,head]

/-- The exact terminal value follows from the genuine callback archive
and paid placement of the selected path. Its earlier raw retirements
are justified by the same forest execution. -/
theorem terminal_exact (C : Context geometry) {v start : Fin n} {j : Fin geometry.bodyCount}
    (entrySite : BodySite geometry j start) (dist : Fin n → ℝ≥0) (metric : ∀ x, IsDistance (graph es) s x (dist x))
    {base d : ℝ≥0} (entered : OriginalWalk (graph es) s start base)
    (walk : BodyWalk geometry j start v d) (positive : 0<d)
    (best : IsDistance (graph es) s v (base+d))
    {clock clone : Role} (terminal : IsTerminalClone clone) (seen : Seen C ⟨v,clock⟩)
    (paid : ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, (bodyProgram C entrySite dist metric).Paid r.job.location o)
    (due : admits seen.rootRun.job.location seen.sample ⟨v,clone⟩ (dist v)) :
    seen.sample.snapshot.bank.done ⟨v,clone⟩ = some (base+d) := by
  let p := bodyProgram C entrySite dist metric
  have adjust (job : Job (Address n) (Address n)) (found : job∈C.jobs) :
      ∀ x, Monotone (job.location.ports.adjust x) := by
    obtain ⟨bottom,port⟩ := C.ports job found
    rw [port]
    exact fun x => NativeRoles.adjusted_mono (NativeRoles.table geometry) bottom x
  have sound := forest_exact p C.seeds C.jobs (NativeSelectedPaths.initial (s := s))
    (initial_good (A := Address n) p (NativeSelectedPaths.hard s) rfl) adjust paid
  have closed := (sound.2 seen.rootRun seen.opened seen.sample seen.archived).2 ⟨v,clone⟩
    (NativeBodyPaths.terminal_prefix entered walk positive best terminal) due
  have eq : dist v = base+d := le_antisymm ((metric v).2 _ best.1) (best.2 _ (metric v).1)
  exact eq ▸ closed

end Body

end UndirectedSSSP.NativePassiveReceipts
