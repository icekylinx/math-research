import NativeChronology
import NativePassiveReceipts
import NativeRoleReady

/-! Once-only ready replay keeps the actual earlier sample, including
the literal typed frontier used by its clamped scalar offers. -/

noncomputable section

namespace UndirectedSSSP.NativeReadyChronology

open scoped NNReal
open NativeCuts (Clock Cut)
open NativePhysicalCalendar (Addressing Sample State)
open NativePassiveReceipts (Committed snapshot)
open NativeRootForest (Job)
open ClosedPhysicalRoot (Book)
open PhysicalBusiness (GraphRows)
open ProxyCalendar (Fire)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}
variable {rows : GraphRows g point}

def Emitted (item : ReadyItems.Registration rows) {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree)
    (o : Sample A T tree) (z : ℝ≥0) (book : Book A T) : Prop :=
  ReadyItems.Matching item o.reading.event ∧ o.snapshot.bank.done item.batch.ticket = some z ∧
    ∀ r ∈ item.batch.rows, ∀ target scalar, RegisteredReceivers.intended z r = some (target,scalar) →
      ProxyCalendar.emit o.reading.event target scalar
        (fun _ => o.reading.cut (loc.address (loc.ports.destination target))) ∈ book.offers

omit [DecidableEq A] [DecidableEq T] in
private theorem Emitted.keeps {item : ReadyItems.Registration rows} {tree : MarkTree.Tree ℝ}
    {loc : Addressing A T tree} {o : Sample A T tree} {z : ℝ≥0} {before after : Book A T}
    (early : Emitted item loc o z before) (extendsBook : GraphActivation.Extension before after) :
    Emitted item loc o z after :=
  ⟨early.1,early.2.1,fun r installed t k got => extendsBook.offer _ (early.2.2 r installed t k got)⟩

structure History (item : ReadyItems.Registration rows) {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree)
    (state : State A T tree) : Prop where
  permanent : ∀ o ∈ state.samples, ∀ z, o.snapshot.bank.done item.batch.ticket = some z →
    state.book.physical.bank.done item.batch.ticket = some z
  consumed : item.id ∈ state.book.physical.spent →
    ∃ o ∈ state.samples, ∃ z, o.reading.event.serial < state.book.next ∧ Emitted item loc o z state.book
  observed : ∀ o ∈ state.samples, ReadyItems.Matching item o.reading.event →
    ∀ z, o.snapshot.bank.done item.batch.ticket = some z →
      ∃ earlier ∈ state.samples, earlier.reading.event.serial ≤ o.reading.event.serial ∧
        Emitted item loc earlier z state.book

private theorem commit (item : ReadyItems.Registration rows) {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree)
    (site : MarkTree.Site tree) (a : A) (cuts : MarkTree.Site tree → Cut ℝ) (fire : Fire) (state : State A T tree)
    (prior : History item loc state) : History item loc (NativePhysicalCalendar.act loc rows site a cuts fire state) := by
  let o := snapshot loc rows site a cuts fire state
  let c := o.reading.event
  let inherited := NativePhysicalCalendar.cutsFor loc cuts
  let gate := ClosedPhysicalRoot.gate loc.ports inherited
  let e : RawRetirement.Event T ℝ≥0 := ⟨[],gate c⟩
  let snap := o.snapshot
  let front := fun y => inherited (loc.ports.destination y)
  let work := ClosedPhysicalRoot.work loc.ports rows inherited a fire.key state.book
  let after := NativePhysicalCalendar.act loc rows site a cuts fire state
  have actBook : after.book = work.1 := NativePhysicalCalendar.act_book loc rows site a cuts fire state
  have contains : after.samples = o :: state.samples := rfl
  have next : after.book.next = state.book.next + 1 := by
    rw [actBook]
    rfl
  have extension : GraphActivation.Extension state.book after.book := by
    rw [actBook]
    exact (GraphActivation.commit loc.ports rows inherited a fire.key state.book state.book
      ⟨GraphActivation.Extension.refl _,fun _ h => .inl h⟩).1
  have current (z : ℝ≥0) (had : state.book.physical.bank.done item.batch.ticket = some z) :
      snap.bank.done item.batch.ticket = some z :=
    ReadyItems.frozen (RawRetirement.InCut e) rows.internal rows.tickets rows.tickets.length state.book.physical.bank
      item.batch.ticket z had
  have preserved : after.book.physical.bank.done = snap.bank.done := by
    rw [actBook]
    exact ReadyItems.business_frozen c snap front rows.batches (snap,[])
  have drain := ReadyItems.drain rows item c snap front
  have receiver (matched : ReadyItems.Matching item c) (z : ℝ≥0) (known : snap.bank.done item.batch.ticket = some z) :
      ∃ earlier ∈ after.samples, earlier.reading.event.serial ≤ c.serial ∧ Emitted item loc earlier z after.book := by
    by_cases used : item.id ∈ state.book.physical.spent
    · obtain ⟨earlier,inPast,price,serial,emitted⟩ := prior.consumed used
      have stamp : price = z :=
        Option.some.inj ((current price (prior.permanent earlier inPast price emitted.2.1)).symm.trans known)
      exact ⟨earlier,contains.symm ▸ List.mem_cons_of_mem _ inPast,serial.le,stamp ▸ emitted.keeps extension⟩
    · refine ⟨o,contains.symm ▸ List.mem_cons_self ..,le_rfl,matched,known,?_⟩
      intro r installed y k intended
      have row := drain.2 used matched z known r installed y k intended
      rw [actBook]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,row,rfl⟩)
  constructor
  · intro seen archived z known
    rw [contains] at archived
    rw [preserved]
    rcases List.mem_cons.mp archived with rfl | old
    · exact known
    · exact current z (prior.permanent seen old z known)
  · intro used
    have spent : item.id ∈ (rows.deliver c front snap).1.spent := by
      change item.id ∈ after.book.physical.spent at used
      rw [actBook] at used
      exact used
    rcases drain.1.mp spent with past | ⟨matched,z,known⟩
    · obtain ⟨writer,atWriter,price,serial,emitted⟩ := prior.consumed past
      refine ⟨writer,contains.symm ▸ List.mem_cons_of_mem _ atWriter,price,?_,emitted.keeps extension⟩
      change writer.reading.event.serial < after.book.next
      rw [next]
      exact Nat.lt_succ_of_lt serial
    · obtain ⟨writer,atWriter,serial,emitted⟩ := receiver matched z known
      refine ⟨writer,atWriter,z,?_,emitted⟩
      change writer.reading.event.serial < after.book.next
      rw [next]
      exact Nat.lt_succ_of_le serial
  · intro seen archived matchAt z known
    rw [contains] at archived
    rcases List.mem_cons.mp archived with rfl | old
    · exact receiver matchAt z known
    · obtain ⟨writer,atWriter,serial,emitted⟩ := prior.observed seen old matchAt z known
      exact ⟨writer,contains.symm ▸ List.mem_cons_of_mem _ atWriter,serial,emitted.keeps extension⟩

private theorem committed_history (item : ReadyItems.Registration rows) {tree : MarkTree.Tree ℝ}
    {loc : Addressing A T tree} {first last : State A T tree} {n : Nat} {trace : List Fire}
    (chain : ScalarExecution.Chain (Committed loc rows) n first trace last) (prior : History item loc first) :
    History item loc last := by
  induction chain with
  | nil => exact prior
  | cons _ action _ ih =>
    obtain ⟨site,a,cuts,rfl⟩ := action
    exact ih (commit item loc site a cuts _ _ prior)

/-- An item fresh on entry remembers the actual writer's typed reading.
That exact snapshot supplies every registered archived scalar, even when
the observed callback is later than the one that consumed it. -/
theorem job_history (rows : GraphRows g point) (item : ReadyItems.Registration rows)
    (job : Job A T) (book : Book A T) (fresh : item.id ∉ book.physical.spent) :
    History item job.location (job.run rows book).result.1 := by
  exact committed_history item (NativePassiveReceipts.job_committed job rows book)
    ⟨fun _ h => by contradiction,fun used => (fresh used).elim,fun _ h => by contradiction⟩

private theorem other_root (rows : GraphRows g point) (item : ReadyItems.Registration rows)
    (job : Job A T) (different : job.id ≠ item.root) (book : Book A T) (fresh : item.id ∉ book.physical.spent) :
    item.id ∉ (job.run rows book).after.physical.spent := by
  have kept := NativeRootReceipts.preserves rows (fun b => item.id ∉ b.physical.spent) [job.id] [job] ?_ book fresh
  · have yes : GraphForest.rootEnabled [job.id] book job.id = true :=
      (GraphActivation.enabled_iff _ _ _).mpr (.inl (List.mem_singleton_self _))
    simpa only [NativeRootForest.run,yes,ite_true] using kept
  · intro chosen contained cuts a key b prior used
    obtain rfl := List.mem_singleton.mp contained
    let ports := chosen.location.ports
    let c := ClosedPhysicalRoot.event ports a key b.next
    let snap := rows.passive (ClosedPhysicalRoot.gate ports cuts) c b.physical
    have h := ReadyItems.drain rows item c snap (fun y => cuts (ports.destination y))
    rcases h.1.mp used with old | ⟨matched,price,has⟩
    · exact prior old
    · exact different matched.2.1

/-- A group cannot be consumed before its unique ordered root opens:
every preceding job has a different first-group root coordinate. -/
theorem fresh_at_root (rows : GraphRows g point) (item : ReadyItems.Registration rows) (seeds : List Nat)
    (jobs : List (Job A T)) (ordered : jobs.Pairwise (fun a b => a.id < b.id)) (book : Book A T)
    (fresh : item.id ∉ book.physical.spent) (r : NativeRootForest.Executed A T)
    (opened : r ∈ (NativeRootForest.run rows seeds jobs book).opened)
    (home : r.job.id = item.root) : item.id ∉ r.before.physical.spent := by
  induction jobs generalizing book with
  | nil => simp [NativeRootForest.run] at opened
  | cons first rest ih =>
    unfold NativeRootForest.run at opened
    split at opened
    · rcases List.mem_cons.mp opened with rfl | later
      · exact fresh
      · have belongs := (NativeRootForest.entered rows seeds rest (first.run rows book).after r later).1
        have different : first.id ≠ item.root := by
          rw [← home]
          exact Nat.ne_of_lt ((List.pairwise_cons.mp ordered).1 _ belongs)
        exact ih ordered.tail _ (other_root rows item first different book fresh) later
    · exact ih ordered.tail book fresh opened

/-- The native forest gives each real consumed item the exact archived
writer frontier from its own ordered root. -/
theorem opened_history (rows : GraphRows g point) (item : ReadyItems.Registration rows) (seeds : List Nat)
    (jobs : List (Job A T)) (ordered : jobs.Pairwise (fun a b => a.id < b.id)) (source : T)
    (r : NativeRootForest.Executed A T) (opened : r ∈ (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).opened)
    (home : r.job.id = item.root) : History item r.job.location r.result.1 := by
  have ready := fresh_at_root rows item seeds jobs ordered (GraphForest.initial source) (by simp [GraphForest.initial,PhysicalBusiness.initial]) r opened home
  have real := (NativeRootForest.entered rows seeds jobs (GraphForest.initial source) r opened).2.1
  have resultEq : r.result = (r.job.run rows r.before).result := by
    cases r with
    | mk job before result =>
      dsimp only [Job.run] at real ⊢
      simpa only [NativeRootForest.Executed.mk.injEq,heq_eq_eq,true_and] using real
  rw [resultEq]
  exact job_history rows item r.job r.before ready

private theorem job_reading (rows : GraphRows g point) (job : Job A T) (book : Book A T)
    (o : Sample A T job.tree) (observed : o ∈ (job.run rows book).samples) :
    o.reading ∈ (job.run rows book).readings := by
  let template := NativeSchedule.compile (job.layout book) (job.opening book) (job.cap book) (job.window_bounds book)
  have traced := NativePhysicalCalendar.decorate_run job.location rows template id id book.next (job.initial book) rfl
  have same : NativePhysicalCalendar.liftReading (id : MarkTree.Site job.tree → _) id = id := by
    funext r
    cases r
    rfl
  have empty : (job.initial book).samples = [] := rfl
  let complete := NativeSchedule.run (NativePhysicalCalendar.decorate job.location rows template id id)
    book.next (job.initial book)
  have mappedComplete : complete.1.samples.map Sample.reading = complete.2.reverse := by
    simpa only [same,List.map_id_fun,id_eq,empty,List.map_nil,List.append_nil] using traced.2
  have mapped : (job.run rows book).samples.map Sample.reading = (job.run rows book).readings.reverse := mappedComplete
  have reading : o.reading ∈ (job.run rows book).samples.map Sample.reading := List.mem_map.mpr ⟨o,observed,rfl⟩
  rw [mapped] at reading
  exact List.mem_reverse.mp reading

/-- Whether a receiver already fired or still needs a clock, a ready
item's actual archived original scalar gives its paid ideal deadline.
The earlier emitter and its exact clamp are found in real job history. -/
theorem proxy_deadline (rows : GraphRows g point) (item : ReadyItems.Registration rows) (job : Job A T)
    (book : Book A T) (fresh : item.id ∉ book.physical.spent)
    (registered : NativePrices.Registered job.location.ports rows)
    (injective : Function.Injective (fun a => (job.location.ports.template a).address))
    (nonnegative : ProxyCalendar.ObservedForest.Nonnegative job.tree)
    (ideal : Sample A T job.tree) (actual : ideal ∈ (job.run rows book).samples)
    (matching : ReadyItems.Matching item ideal.reading.event) (z : ℝ≥0)
    (retired : ideal.snapshot.bank.done item.batch.ticket = some z)
    (receiver : NativeSchedule.Reading job.tree) (seen : receiver ∈ (job.run rows book).readings)
    (distinct : ideal.reading.address ≠ receiver.address)
    (row : PhysicalBusiness.Row g point item.batch.ticket) (installed : row ∈ item.batch.rows)
    (target : Fire) (home : target.root = job.id) (destination : target.address = receiver.event.address)
    (address : job.location.address (job.location.ports.destination target) = receiver.address)
    (candidate limit : ℝ) (intended : RegisteredReceivers.intended z row = some (target,candidate))
    (paid : ideal.reading.event.key + ProxyCalendar.ObservedForest.barrier ideal.reading.address receiver.address ≤ limit)
    (scalar : candidate ≤ limit) :
    receiver.event.key ≤ limit := by
  obtain ⟨writer,selected,ordered,emission⟩ := (job_history rows item job book fresh).observed ideal actual matching z retired
  have real := emission.2.2 row installed target candidate intended
  rw [address] at real
  exact NativeChronology.proxy_deadline rows job book registered injective nonnegative
    (job_reading rows job book writer selected) (job_reading rows job book ideal actual)
    seen ordered distinct target home destination candidate limit paid scalar real

/-- The actual opened-root version needs no fresh-item or emitted-offer
hypothesis. The uniquely numbered earlier ready consumer and its literal
archived cut are both reconstructed from this execution. -/
theorem opened_proxy_deadline (rows : GraphRows g point) (item : ReadyItems.Registration rows) (seeds : List Nat)
    (jobs : List (Job A T)) (ordered : jobs.Pairwise (fun a b => a.id < b.id)) (source : T)
    (r : NativeRootForest.Executed A T) (opened : r ∈ (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).opened)
    (itemHome : r.job.id = item.root) (registered : NativePrices.Registered r.job.location.ports rows)
    (injective : Function.Injective (fun a => (r.job.location.ports.template a).address))
    (nonnegative : ProxyCalendar.ObservedForest.Nonnegative r.job.tree)
    (ideal : Sample A T r.job.tree) (actual : ideal ∈ r.samples)
    (matching : ReadyItems.Matching item ideal.reading.event) (z : ℝ≥0)
    (retired : ideal.snapshot.bank.done item.batch.ticket = some z)
    (receiver : NativeSchedule.Reading r.job.tree) (seen : receiver ∈ r.readings)
    (distinct : ideal.reading.address ≠ receiver.address)
    (row : PhysicalBusiness.Row g point item.batch.ticket) (installed : row ∈ item.batch.rows)
    (target : Fire) (home : target.root = r.job.id) (destination : target.address = receiver.event.address)
    (address : r.job.location.address (r.job.location.ports.destination target) = receiver.address)
    (candidate limit : ℝ) (intended : RegisteredReceivers.intended z row = some (target,candidate))
    (paid : ideal.reading.event.key + ProxyCalendar.ObservedForest.barrier ideal.reading.address receiver.address ≤ limit)
    (scalar : candidate ≤ limit) :
    receiver.event.key ≤ limit := by
  have fresh := fresh_at_root rows item seeds jobs ordered (GraphForest.initial source)
    (by simp [GraphForest.initial,PhysicalBusiness.initial]) r opened itemHome
  have executed := (NativeRootForest.entered rows seeds jobs (GraphForest.initial source) r opened).2.1
  have resultEq : r.result = (r.job.run rows r.before).result := by
    cases r with
    | mk job before result =>
      dsimp only [Job.run] at executed ⊢
      simpa only [NativeRootForest.Executed.mk.injEq,heq_eq_eq,true_and] using executed
  have actualSample : ideal ∈ (r.job.run rows r.before).samples := by
    change ideal ∈ (r.job.run rows r.before).result.1.samples
    rwa [← resultEq]
  have actualReading : receiver ∈ (r.job.run rows r.before).readings := by
    change receiver ∈ (r.job.run rows r.before).result.2
    rwa [← resultEq]
  exact proxy_deadline rows item r.job r.before fresh registered injective nonnegative ideal actualSample matching z retired
    receiver actualReading distinct row installed target home destination address candidate limit intended paid scalar

section Roles

variable {n m k r : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k}

omit [DecidableEq T] in
private theorem cast_destination {x y : T} (eq : x = y) (row : PhysicalBusiness.Row g point x) :
    NativePrices.destination (Eq.mp (congrArg (PhysicalBusiness.Row g point) eq) row) = NativePrices.destination row := by
  cases eq
  rfl

/-- Ready buckets transport only the dependent source address of a row.
The actual compiler's scalar target and its declared native address
remain valid in every bucket as well as the ordinary writer batches. -/
theorem grouped_registered (geometry : HardeningPipeline.Geometry es p) (factor : ℝ≥0)
    (placed : NativeRoles.Placement n) (table : NativeRoleReady.PlacementTable es r) (root : Nat)
    (bottom : NativeRoles.Address n → ℝ) :
    NativePrices.Registered (NativeRoles.ports geometry placed root bottom)
      (NativeRoleReady.compile geometry factor placed table) := by
  intro batch stored row inBatch receiver target home
  change batch ∈ (NativeRoles.compile geometry factor placed (fun _ => none)).batches ++ _ at stored
  rcases List.mem_append.mp stored with ordinary | grouped
  · exact NativeRoles.compile_registered geometry factor placed (fun _ => none) root bottom batch ordinary row inBatch receiver target home
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp grouped
    let group := table.groups.get j
    let cache := NativeRoles.table geometry
    let edges := HardeningPipeline.edges es
    let ops := NativeRoles.operations edges cache factor
    let buckets := BusinessIndex.bucketed table.key ops
    change row ∈ (buckets.get j).filterMap (fun op =>
      if h : op.tail = group.ticket then some (Eq.mp (congrArg
        (PhysicalBusiness.Row (OriginalRows.graph edges) NativeRoles.Address.site) h) (op.row cache placed)) else none) at inBatch
    obtain ⟨op,_,rowBuilt⟩ := List.mem_filterMap.mp inBatch
    split at rowBuilt
    next source =>
      have typed := Option.some.inj rowBuilt
      subst row
      have atOp : NativePrices.destination (op.row cache placed) = some receiver :=
        (cast_destination source (op.row cache placed)).symm.trans target
      unfold NativeRoles.Operation.row at atOp
      split at atOp
      · contradiction
      · have equal := Option.some.inj atOp
        subst receiver
        change (NativeRoles.fire cache placed (NativeRoles.Address.decode s (NativeRoles.fire cache placed op.head).address)).address = _
        rw [show (NativeRoles.fire cache placed op.head).address = op.head.index.val from rfl,NativeRoles.Address.decode_index]
        rfl
    next => contradiction

end Roles

end UndirectedSSSP.NativeReadyChronology
