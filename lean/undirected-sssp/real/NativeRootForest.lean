import NativeRoles
import NativeRolePrices

/-! Process heterogeneous native roots over one physical book. Activation
and initial forces read the actual earlier scalar archive. Every opened
root keeps its dependent typed readings and its physical callback samples. -/

noncomputable section

namespace UndirectedSSSP.NativeRootForest

open scoped NNReal
open MarkTree (Site)
open NativeCuts (Clock Cut)
open NativeSchedule (Plan Layout Reading lowerCut)
open NativePhysicalCalendar (Addressing State Sample)
open ClosedPhysicalRoot (Book)
open PhysicalBusiness (GraphRows Sound)
open OriginalOutput (Graph IsDistance)
open RoleBaselines (Model)
open NativePrices (BookOK Registered)
open GraphActivation (Extension RootOrigin)
open WindowExhaustion (Sites)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : Graph V ℝ≥0 Id} {point : T → V} {src : V}

/-- A job keeps the real handles used for its extrema separate from all
of its statically typed sites, including virtual observation sites. A
layout may build its native windows from the actual entry book. -/
structure Job (A T : Type*) where
  tree : MarkTree.Tree ℝ
  location : Addressing A T tree
  handles : Sites A
  owns : ∀ site a, location.handle site = some a → handles.Owns a
  force : Book A T → A → ℝ
  layout : Book A T → Layout (State A T tree) tree

abbrev Job.id (job : Job A T) : Nat := job.location.ports.root

def Job.quote (job : Job A T) (book : Book A T) (a : A) : ℝ :=
  ArchiveRoot.key job.location.ports job.force book a

def Job.extrema (job : Job A T) (book : Book A T) : ℝ × ℝ := ArchiveRoot.extrema job.handles (job.quote book)

def Job.opening (job : Job A T) (book : Book A T) : ℝ := (job.extrema book).1

def Job.cap (job : Job A T) (book : Book A T) : Cut ℝ := ⟨(job.extrema book).2,true⟩

omit [DecidableEq A] [DecidableEq T] in
theorem Job.window_bounds (job : Job A T) (book : Book A T) : (lowerCut (job.opening book)).Included (job.cap book) := by
  obtain ⟨a,actual⟩ := ArchiveRoot.occupied job.handles
  obtain ⟨below,above⟩ := ArchiveRoot.inside job.handles (job.quote book) a actual
  intro value inCut
  exact (lt_of_not_ge inCut).le.trans (below.trans above)

def Job.initial (job : Job A T) (book : Book A T) : State A T job.tree :=
  NativePhysicalCalendar.initial book (job.quote book) (job.opening book)

omit [DecidableEq A] [DecidableEq T] in
theorem Job.initial_key_inside (job : Job A T) (book : Book A T) (site : Site job.tree) (a : A)
    (assigned : job.location.handle site = some a) :
    NativeSchedule.Contains (job.opening book) (job.cap book) ((job.initial book).machine.key a) :=
  ArchiveRoot.inside job.handles (job.quote book) a (job.owns _ _ assigned)

/-- Record the dependent execution product and the actual entry book.
The readings remain indexed by the chosen root's own static tree. -/
structure Executed (A T : Type*) where
  job : Job A T
  before : Book A T
  result : State A T job.tree × List (Reading job.tree)

abbrev Executed.after (record : Executed A T) : Book A T := record.result.1.book
abbrev Executed.readings (record : Executed A T) : List (Reading record.job.tree) := record.result.2
abbrev Executed.samples (record : Executed A T) : List (Sample A T record.job.tree) := record.result.1.samples

def Job.run (job : Job A T) (rows : GraphRows g point) (book : Book A T) : Executed A T :=
  ⟨job,book,NativePhysicalCalendar.run job.location rows (job.layout book) (job.opening book) (job.cap book)
    (job.window_bounds book) (job.initial book)⟩

structure Result (A T : Type*) where
  book : Book A T
  opened : List (Executed A T)

/-- Test activation against the current archive, then pass the resulting
physical book to the next root. Cold jobs do no physical work. -/
def run (rows : GraphRows g point) (seeds : List Nat) : List (Job A T) → Book A T → Result A T
  | [], book => ⟨book,[]⟩
  | job :: later, book =>
    if GraphForest.rootEnabled seeds book job.id then
      let entered := job.run rows book
      let rest := run rows seeds later entered.after
      ⟨rest.book,entered :: rest.opened⟩
    else run rows seeds later book

omit [DecidableEq A] [DecidableEq T] in
private theorem RootOrigin.compose {root : Nat} {a b c : Book A T} (x : RootOrigin root a b)
    (y : RootOrigin root b c) : RootOrigin root a c := by
  refine ⟨x.1.trans y.1,?_⟩
  intro o found
  rcases y.2 o found with before | written
  · exact x.2 o before
  · exact .inr written

private theorem act_origin {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows g point)
    (site : Site tree) (a : A) (cuts : Site tree → Cut ℝ) (f : ProxyCalendar.Fire) (state : State A T tree) :
    RootOrigin loc.ports.root state.book (NativePhysicalCalendar.act loc rows site a cuts f state).book := by
  rw [NativePhysicalCalendar.act_book]
  exact GraphActivation.commit loc.ports rows (NativePhysicalCalendar.cutsFor loc cuts) a f.key state.book state.book
    ⟨Extension.refl _,fun _ h => .inl h⟩

private theorem plan_origin {tree sub : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows g point)
    {lo : ℝ} {hi : Cut ℝ} (plan : Plan (State A T tree) sub lo hi) (embed : Site sub → Site tree)
    (lift : (Site sub → Cut ℝ) → Site tree → Cut ℝ) :
    ScalarExecution.Licensed (fun before _ after => RootOrigin loc.ports.root before.book after.book)
      (NativePhysicalCalendar.decorate loc rows plan embed lift) := by
  induction plan with
  | skip => trivial
  | choose _ current ih => exact fun s => ih s embed lift
  | @leaf mark lo hi valid old =>
    cases found : loc.handle (embed (.vertex mark)) with
    | none => simp only [NativePhysicalCalendar.decorate,found,ScalarExecution.Licensed]
    | some a =>
      simp only [NativePhysicalCalendar.decorate,found,ScalarExecution.Licensed,ScalarExecution.SoundAction]
      intro state f eligible serial
      exact act_origin loc rows _ a _ _ state
  | cell _ _ _ il ir => exact ⟨il _ _,ir _ _⟩
  | within _ _ _ ih => exact ih embed lift
  | next _ _ _ il ir => exact ⟨il embed lift,ir embed lift⟩

omit [DecidableEq A] [DecidableEq T] in
private theorem chain_origin {tree : MarkTree.Tree ℝ} {root : Nat} {n : Nat} {a b : State A T tree} {xs}
    (trace : ScalarExecution.Chain (fun before _ after => RootOrigin root before.book after.book) n a xs b) :
    RootOrigin root a.book b.book := by
  induction trace with
  | nil => exact ⟨Extension.refl _,fun _ h => .inl h⟩
  | cons _ step _ ih => exact RootOrigin.compose step ih

theorem Job.origin (job : Job A T) (rows : GraphRows g point) (book : Book A T) :
    RootOrigin job.id book (job.run rows book).after := by
  let template := NativeSchedule.compile (job.layout book) (job.opening book) (job.cap book) (job.window_bounds book)
  let plan := NativePhysicalCalendar.decorate job.location rows template _root_.id _root_.id
  exact chain_origin (ScalarExecution.executed
    (fun before _ after => RootOrigin job.id before.book after.book) plan
    (plan_origin job.location rows template _root_.id _root_.id) book.next (job.initial book))

theorem retains (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T)) (book : Book A T) :
    Extension book (run rows seeds jobs book).book := by
  induction jobs generalizing book with
  | nil => exact Extension.refl _
  | cons job later ih =>
    unfold run
    split
    · exact (job.origin rows book).1.trans (ih (job.run rows book).after)
    · exact ih book

/-- Every recorded root was present in the program and entered on its
actual book. Future offers therefore cannot justify its activation. Its
own archive is retained in the final physical book. -/
theorem entered (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T)) (book : Book A T) :
    ∀ r ∈ (run rows seeds jobs book).opened, r.job ∈ jobs ∧
      r = r.job.run rows r.before ∧
      (r.job.id ∈ seeds ∨ ∃ o ∈ r.before.offers, o.targetRoot = r.job.id ∧ o.sourceRoot < r.job.id) ∧
      Extension r.after (run rows seeds jobs book).book := by
  induction jobs generalizing book with
  | nil => simp [run]
  | cons job later ih =>
    unfold run
    split
    · rename_i launched
      intro r seen
      rcases List.mem_cons.mp seen with rfl | past
      · exact ⟨List.mem_cons_self ..,rfl,(GraphActivation.enabled_iff ..).mp launched,
          retains rows seeds later (job.run rows book).after⟩
      · obtain ⟨belongs,same,enabled,ext⟩ := ih (job.run rows book).after r past
        exact ⟨List.mem_cons_of_mem _ belongs,same,enabled,ext⟩
    · intro r seen
      obtain ⟨belongs,same,enabled,ext⟩ := ih book r seen
      exact ⟨List.mem_cons_of_mem _ belongs,same,enabled,ext⟩

/-- Successful callbacks issued by each root occupy exactly the next
contiguous range of serial numbers in the common book. -/
theorem Job.serials (job : Job A T) (rows : GraphRows g point) (book : Book A T) :
    let output := job.run rows book
    NativeSchedule.Serial book.next (output.readings.map Reading.event) ∧
      output.after.next = book.next + output.readings.length := by
  let template := NativeSchedule.compile (job.layout book) (job.opening book) (job.cap book) (job.window_bounds book)
  let plan := NativePhysicalCalendar.decorate job.location rows template _root_.id _root_.id
  exact ⟨NativeSchedule.serials plan book.next (job.initial book),
    (NativePhysicalCalendar.decorate_run job.location rows template _root_.id _root_.id book.next (job.initial book) rfl).1⟩

def Executed.fires (r : Executed A T) : List ProxyCalendar.Fire := r.readings.map Reading.event

theorem run_serials (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T)) (book : Book A T) :
    let r := run rows seeds jobs book
    NativeSchedule.Serial book.next (r.opened.flatMap Executed.fires) ∧
      r.book.next = book.next + (r.opened.flatMap Executed.fires).length := by
  induction jobs generalizing book with
  | nil => exact ⟨NativeSchedule.Serial.empty _,rfl⟩
  | cons job later ih =>
    unfold run
    split
    · let cur := job.run rows book
      have first : NativeSchedule.Serial book.next cur.fires := (job.serials rows book).1
      have count : cur.after.next = book.next + cur.fires.length := by
        simpa only [Executed.fires,List.length_map] using (job.serials rows book).2
      have future := ih cur.after
      rw [count] at future
      exact ⟨first.append future.1,by simpa only [List.flatMap_cons,List.length_append,Nat.add_assoc] using future.2⟩
    · exact ih book


/-- A new scalar offer comes from a root that really opened and executed.
This also retains offers that entered the driver before its first job. -/
theorem offer_origin (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T)) (book : Book A T) :
    ∀ o ∈ (run rows seeds jobs book).book.offers, o ∈ book.offers ∨
      ∃ r ∈ (run rows seeds jobs book).opened, o.sourceRoot = r.job.id := by
  induction jobs generalizing book with
  | nil => exact fun _ h => .inl h
  | cons job later ih =>
    unfold run
    split
    · intro o seen
      rcases ih (job.run rows book).after o seen with first | ⟨r,actual,source⟩
      · rcases (job.origin rows book).2 o first with old | new
        · exact .inl old
        · exact .inr ⟨job.run rows book,List.mem_cons_self ..,new⟩
      · exact .inr ⟨r,List.mem_cons_of_mem _ actual,source⟩
    · exact ih book

/-- For an ordered root list, a root enabled by the final archive must have
been enabled when the driver reached it. Offers from later jobs cannot
retroactively open a skipped root. -/
theorem activated (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (ordered : jobs.Pairwise (fun x y => x.id < y.id)) (book : Book A T)
    (job : Job A T) (belongs : job ∈ jobs)
    (enabled : GraphForest.rootEnabled seeds (run rows seeds jobs book).book job.id = true) :
    ∃ r ∈ (run rows seeds jobs book).opened, r.job = job := by
  induction jobs generalizing book with
  | nil => contradiction
  | cons first rest ih =>
    by_cases on : GraphForest.rootEnabled seeds book first.id = true
    · simp only [run,ite_eq_left on] at enabled ⊢
      rcases List.mem_cons.mp belongs with rfl | later
      · exact ⟨job.run rows book,List.mem_cons_self ..,rfl⟩
      · obtain ⟨r,part,same⟩ := ih ordered.tail (first.run rows book).after later enabled
        exact ⟨r,List.mem_cons_of_mem _ part,same⟩
    · simp only [run,ite_eq_right on] at enabled ⊢
      rcases List.mem_cons.mp belongs with rfl | later
      · exfalso
        apply on
        apply (GraphActivation.enabled_iff ..).mpr
        rcases (GraphActivation.enabled_iff ..).mp enabled with seed | ⟨o,heard,dest,earlier⟩
        · exact .inl seed
        · rcases offer_origin rows seeds rest book o heard with old | ⟨r,actual,source⟩
          · exact .inr ⟨o,old,dest,earlier⟩
          · have jobMem := (entered rows seeds rest book r actual).1
            have rootOrder := (List.pairwise_cons.mp ordered).1 r.job jobMem
            exact False.elim (not_lt_of_ge rootOrder.le (source ▸ earlier))
      · exact ih ordered.tail book later enabled

/-- The proof premise for administrative forces. Runtime keys take the
minimum of that force and the actual incoming scalar offers, before any
native local window is visited. -/
def Job.Calibrated (job : Job A T) (prices : Model V) (graph : Graph V ℝ≥0 Id) (source : V) (point : T → V) : Prop :=
  ∀ b, RoleBaselines.Valid prices graph source point b → ∀ a,
    prices.baseline (job.location.ports.template a).address ≤ job.force b a

theorem Job.run_priced (job : Job A T) (rows : GraphRows g point) (prices : Model V)
    (metric : ∀ v, IsDistance g src v (prices.distance v))
    (typed : ∀ b ∈ rows.batches, ∀ r ∈ b.rows, prices.Typed r)
    (registered : Registered job.location.ports rows) (force : job.Calibrated prices g src point)
    (book : Book A T) (prior : BookOK prices g src point book) : BookOK prices g src point (job.run rows book).after := by
  have before : NativeRolePrices.Priced (g := g) (src := src) (point := point) prices job.location (job.initial book) :=
    ⟨prior,fun a => ArchiveRoot.lower prices job.location.ports job.force book a (force book prior.1 a) prior.1.2⟩
  exact (NativeRolePrices.run_priced prices job.location rows metric typed registered (job.layout book)
    (job.opening book) (job.cap book) (job.window_bounds book) (job.initial book) before).1

/-- Actual earlier offers preserve calibration through each root. The
returned book and every typed record's entry and exit books are priced. -/
theorem run_priced (rows : GraphRows g point) (prices : Model V)
    (metric : ∀ v, IsDistance g src v (prices.distance v))
    (typed : ∀ b ∈ rows.batches, ∀ r ∈ b.rows, prices.Typed r)
    (seeds : List Nat) (jobs : List (Job A T))
    (registered : ∀ j ∈ jobs, Registered j.location.ports rows)
    (force : ∀ j ∈ jobs, j.Calibrated prices g src point)
    (book : Book A T) (prior : BookOK prices g src point book) :
    let output := run rows seeds jobs book
    BookOK prices g src point output.book ∧
      ∀ r ∈ output.opened, BookOK prices g src point r.before ∧ BookOK prices g src point r.after := by
  induction jobs generalizing book with
  | nil => exact ⟨prior,fun _ h => by contradiction⟩
  | cons job later ih =>
    unfold run
    have regTail (j : Job A T) (h : j ∈ later) := registered j (List.mem_cons_of_mem _ h)
    have forceTail (j : Job A T) (h : j ∈ later) := force j (List.mem_cons_of_mem _ h)
    split
    · have after := job.run_priced rows prices metric typed (registered job (List.mem_cons_self ..))
        (force job (List.mem_cons_self ..)) book prior
      obtain ⟨finished,history⟩ := ih regTail forceTail (job.run rows book).after after
      exact ⟨finished,fun _ known => (List.mem_cons.mp known).elim (fun same => same ▸ ⟨prior,after⟩) (history _)⟩
    · exact ih regTail forceTail book prior

/-- Actual readings of one root carry their own native cursor, and their
physical snapshots remain accessible in the common final archive. -/
theorem observed (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T)) (book : Book A T)
    {record : Executed A T} (opened : record ∈ (run rows seeds jobs book).opened)
    (sound : Sound g src point record.before.physical) {reading : Reading record.job.tree}
    (seen : reading ∈ record.readings) :
    ∃ o ∈ record.samples, o.reading = reading ∧
      NativePhysicalCalendar.Logged record.job.location rows o (run rows seeds jobs book).book ∧
      NativeSchedule.Positioned (record.job.opening record.before) (record.job.cap record.before) reading := by
  have origin := entered rows seeds jobs book record opened
  have start := NativePhysicalCalendar.initial_valid record.job.location rows record.before
    (record.job.quote record.before) (record.job.opening record.before) src sound
  have actual : record.result = NativePhysicalCalendar.run record.job.location rows
      (record.job.layout record.before) (record.job.opening record.before) (record.job.cap record.before)
      (record.job.window_bounds record.before) (record.job.initial record.before) := by
    cases record with
    | mk job before result =>
      have same := origin.2.1
      dsimp only [Job.run] at same ⊢
      simpa only [Executed.mk.injEq,heq_eq_eq,true_and] using same
  have localSeen := seen
  change reading ∈ record.result.2 at localSeen
  rw [actual] at localSeen
  obtain ⟨o,present,eq,logged,placed⟩ := NativePhysicalCalendar.observed record.job.location rows
    (record.job.layout record.before) (record.job.opening record.before) (record.job.cap record.before)
    (record.job.window_bounds record.before) (record.job.initial record.before) src start localSeen
  have inRecord : o ∈ record.samples := by change o ∈ record.result.1.samples; rw [actual]; exact present
  have sampled : (o.reading.event,o.snapshot) ∈ record.after.samples := by
    change (o.reading.event,o.snapshot) ∈ record.result.1.book.samples
    rw [actual]
    exact logged.sample
  have fired : (o.handle,o.reading.event) ∈ record.after.events := by
    change (o.handle,o.reading.event) ∈ record.result.1.book.events
    rw [actual]
    exact logged.event
  have ext := origin.2.2.2
  exact ⟨o,inRecord,eq,⟨logged.assigned,ext.event _ fired,ext.sample _ sampled,logged.template,logged.passive⟩,placed⟩

section Roles

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m} {p : OriginalMarks.Prepared es s k}

/-- NativeRoles supplies both concrete array-row typing and destination
registration. The remaining job obligations concern the supplied force,
chosen windows, and the per-root addresses that the layout can cover. -/
theorem roles_priced (geometry : HardeningPipeline.Geometry es p) (factor : ℝ≥0)
    (placed : NativeRoles.Placement n)
    (ready : NativeRoles.Operation (HardeningPipeline.edges es) → Option NativeRoles.ReadyPlacement)
    (distance : Fin n → ℝ≥0)
    (metric : ∀ v, IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s v (distance v))
    (seeds : List Nat) (jobs : List (Job (NativeRoles.Address n) (NativeRoles.Address n)))
    (bottom : Job (NativeRoles.Address n) (NativeRoles.Address n) → NativeRoles.Address n → ℝ)
    (ports : ∀ j ∈ jobs, j.location.ports = NativeRoles.ports geometry placed j.id (bottom j))
    (force : ∀ j ∈ jobs, j.Calibrated (NativeRoles.baselines geometry distance metric)
      (OriginalRows.graph (HardeningPipeline.edges es)) s NativeRoles.Address.site)
    (book : Book (NativeRoles.Address n) (NativeRoles.Address n))
    (prior : BookOK (NativeRoles.baselines geometry distance metric)
      (OriginalRows.graph (HardeningPipeline.edges es)) s NativeRoles.Address.site book) :
    let output := run (NativeRoles.compile geometry factor placed ready) seeds jobs book
    BookOK (NativeRoles.baselines geometry distance metric) (OriginalRows.graph (HardeningPipeline.edges es))
      s NativeRoles.Address.site output.book := by
  let rows := NativeRoles.compile geometry factor placed ready
  let prices := NativeRoles.baselines geometry distance metric
  have registered : ∀ j ∈ jobs, Registered j.location.ports rows := by
    intro j inside
    rw [ports j inside]
    exact NativeRoles.compile_registered geometry factor placed ready j.id (bottom j)
  exact (run_priced rows prices metric (NativeRoles.compile_typed geometry factor placed ready distance metric)
    seeds jobs registered force book prior).1

end Roles


theorem Job.sound (job : Job A T) (rows : GraphRows g point) (book : Book A T)
    (valid : Sound g src point book.physical) : Sound g src point (job.run rows book).after.physical := by
  have start := NativePhysicalCalendar.initial_valid job.location rows book (job.quote book) (job.opening book) src valid
  exact (NativePhysicalCalendar.run_spec job.location rows (job.layout book) (job.opening book) (job.cap book)
    (job.window_bounds book) (job.initial book) src start).1.1

theorem run_sound (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T)) (book : Book A T)
    (valid : Sound g src point book.physical) :
    let result := run rows seeds jobs book
    Sound g src point result.book.physical ∧
      ∀ r ∈ result.opened, Sound g src point r.before.physical ∧ Sound g src point r.after.physical := by
  induction jobs generalizing book with
  | nil => exact ⟨valid,fun _ h => by contradiction⟩
  | cons job later ih =>
    unfold run
    split
    · have after := job.sound rows book valid
      have next := ih (job.run rows book).after after
      refine ⟨next.1,?_⟩
      intro record actual
      rcases List.mem_cons.mp actual with rfl | tail
      · exact ⟨valid,after⟩
      · exact next.2 _ tail
    · exact ih book valid

/-- The remaining per-job coverage property concerns the issued layout,
not the readiness or placement of any fictitious callback. -/
def Job.Covers (job : Job A T) (rows : GraphRows g point) (book : Book A T) : Prop :=
  ∀ a, job.handles.Owns a → ∃ o ∈ (job.run rows book).samples, o.handle = a

/-- A covered real handle in an activated root has an actual callback and
passive sample in the global book, with the typed native cursor from that
root's own run. -/
theorem activated_handle (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (ordered : jobs.Pairwise (fun x y => x.id < y.id)) (book : Book A T)
    (valid : Sound g src point book.physical)
    {job : Job A T} (belongs : job ∈ jobs) (a : A) (owned : job.handles.Owns a)
    (enabled : GraphForest.rootEnabled seeds (run rows seeds jobs book).book job.id = true)
    (complete : ∀ b, Sound g src point b.physical → job.Covers rows b) :
    ∃ (before : Book A T) (o : Sample A T job.tree), o.handle = a ∧
      NativePhysicalCalendar.Logged job.location rows o (run rows seeds jobs book).book ∧
      NativeSchedule.Positioned (job.opening before) (job.cap before) o.reading := by
  obtain ⟨r,actual,same⟩ := activated rows seeds jobs ordered book job belongs enabled
  have origin := entered rows seeds jobs book r actual
  have initialSound := (run_sound rows seeds jobs book valid).2 r actual |>.1
  have extension : Extension (job.run rows r.before).after (run rows seeds jobs book).book := by
    rw [← same]
    exact origin.2.1 ▸ origin.2.2.2
  obtain ⟨o,present,handle⟩ := complete r.before initialSound a owned
  let initial := job.initial r.before
  have known := NativePhysicalCalendar.initial_valid job.location rows r.before (job.quote r.before)
    (job.opening r.before) src initialSound
  have spec := NativePhysicalCalendar.run_spec job.location rows (job.layout r.before) (job.opening r.before)
    (job.cap r.before) (job.window_bounds r.before) initial src known
  have logged := spec.1.2 o present
  have read : o.reading ∈ ((job.run rows r.before).samples.map Sample.reading) := List.mem_map.mpr ⟨o,present,rfl⟩
  have archive : (job.run rows r.before).samples.map Sample.reading = (job.run rows r.before).readings.reverse := by
    have empty : initial.samples = [] := rfl
    simpa only [Job.run,Executed.samples,Executed.readings,empty,List.map_nil,List.append_nil] using spec.2.2.2.2.2
  rw [archive] at read
  exact ⟨r.before,o,handle,⟨logged.assigned,extension.event _ logged.event,extension.sample _ logged.sample,
    logged.template,logged.passive⟩,spec.2.2.2.1 o.reading (List.mem_reverse.mp read)⟩

end UndirectedSSSP.NativeRootForest
