import NativeSeenPrices
import NativeSelectedLegs

/-! The real high sentinel and H terminal issue the compiled same-body
scalar edge. Their job retains the exact native frontier, which pays
the next actual callback, including a cold later root. -/

noncomputable section

namespace UndirectedSSSP.NativeActivePropagation

open scoped NNReal
open NativeCuts (Clock Cut)
open NativePhysicalCalendar (Addressing Sample State)
open NativePassiveReceipts (Committed snapshot)
open NativeRootForest (Job Executed)
open NativeRoles (Address Role Source Operation)
open NativeSelectedPaths (Context Seen CoversSite graph hard initial)
open NativeExteriorWriters (Writer cache input)
open NativeBodyPaths (BodySite)
open ClosedPhysicalRoot (Book)
open PhysicalBusiness (GraphRows Batch Body Row Donor)
open OriginalOutput (IsDistance Incident)
open ProxyCalendar (Fire Offer)
open ProxyCalendar.ObservedForest (Nonnegative barrier)

local instance : Clock ℝ := ProxyCalendar.realClock

section Archive

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

private def LiteralOffers (rows : GraphRows g point) {tree : MarkTree.Tree ℝ}
    (loc : Addressing A T tree) (state : State A T tree) : Prop :=
  ∀ o ∈ state.samples, ∀ batch ∈ rows.batches, ∀ physical, ExteriorWrites.FixedSource batch o.reading.event o.snapshot physical →
    ∀ row ∈ batch.rows, ∀ target scalar, RegisteredReceivers.intended physical row = some (target,scalar) →
      ProxyCalendar.emit o.reading.event target scalar
        (fun _ => o.reading.cut (loc.address (loc.ports.destination target))) ∈ state.book.offers

private theorem commit (rows : GraphRows g point) {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree)
    (site : MarkTree.Site tree) (a : A) (cuts : MarkTree.Site tree → Cut ℝ) (fire : Fire) (state : State A T tree)
    (prior : LiteralOffers rows loc state) :
    LiteralOffers rows loc (NativePhysicalCalendar.act loc rows site a cuts fire state) := by
  let inherited := NativePhysicalCalendar.cutsFor loc cuts
  let o := snapshot loc rows site a cuts fire state
  let c := o.reading.event
  let front := fun y => inherited (loc.ports.destination y)
  let result := (ClosedPhysicalRoot.work loc.ports rows inherited a fire.key state.book).1
  let extra := ((rows.deliver c front o.snapshot).2.map (ScalarExecution.Proposal.written c))
  intro sample found batch installed raw fixed row registered target scalar price
  change sample ∈ o :: state.samples at found
  change ProxyCalendar.emit sample.reading.event target scalar
    (fun _ => sample.reading.cut (loc.address (loc.ports.destination target))) ∈
    (NativePhysicalCalendar.act loc rows site a cuts fire state).book.offers
  rw [NativePhysicalCalendar.act_book]
  change _ ∈ extra ++ state.book.offers
  rcases List.mem_cons.mp found with rfl | older
  · have issued := RegisteredReceivers.sent c o.snapshot front rows.batches (o.snapshot,[]) batch installed raw fixed
      row registered target scalar price
    exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨target,scalar,front target⟩,issued,rfl⟩)
  · exact List.mem_append_right extra (prior sample older batch installed raw fixed row registered target scalar price)

private theorem retains (rows : GraphRows g point) {tree : MarkTree.Tree ℝ} {loc : Addressing A T tree}
    {first last : State A T tree} {n : Nat} {fires : List Fire}
    (chain : ScalarExecution.Chain (Committed loc rows) n first fires last)
    (prior : LiteralOffers rows loc first) : LiteralOffers rows loc last := by
  induction chain with
  | nil => exact prior
  | cons _ acted _ ih =>
    obtain ⟨site,a,cuts,rfl⟩ := acted
    exact ih (commit rows loc site a cuts _ _ prior)

private theorem job_offers (rows : GraphRows g point) (job : Job A T) (book : Book A T) :
    LiteralOffers rows job.location (job.run rows book).result.1 :=
  retains rows (NativePassiveReceipts.job_committed job rows book) (fun _ h => by contradiction)

private theorem executed_offers (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (book : Book A T) (r : Executed A T) (opened : r ∈ (NativeRootForest.run rows seeds jobs book).opened) :
    LiteralOffers rows r.job.location r.result.1 := by
  rw [NativeEntryRelease.executed_result rows seeds jobs book r opened]
  exact job_offers rows r.job r.before

/-- A scalar emitted by a sampled direct or terminal donor retains the
actual cut at its destination, including the native observation leaf and
the writer's serial. This applies to copy-addressed jobs as well. -/
theorem written_at_cut (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (book : Book A T) (r : Executed A T) (opened : r ∈ (NativeRootForest.run rows seeds jobs book).opened)
    (o : NativePhysicalCalendar.Sample A T r.job.tree) (observed : o ∈ r.samples)
    (batch : PhysicalBusiness.Batch g point) (present : batch ∈ rows.batches) (z : ℝ≥0)
    (donor : ExteriorWrites.FixedSource batch o.reading.event o.snapshot z)
    (row : PhysicalBusiness.Row g point batch.ticket) (installed : row ∈ batch.rows)
    (target : ProxyCalendar.Fire) (scalar : ℝ) (price : RegisteredReceivers.intended z row = some (target,scalar)) :
    ProxyCalendar.emit o.reading.event target scalar
      (fun _ => o.reading.cut (r.job.location.address (r.job.location.ports.destination target))) ∈ r.after.offers :=
  executed_offers rows seeds jobs book r opened o observed batch present z donor row installed target scalar price

end Archive

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {geometry : HardeningPipeline.Geometry es p}

def ActiveDonor (x : Fin n) (source : Source n) : Prop :=
  source = ⟨.sentinel,.direct ⟨x,.sentinel⟩⟩ ∨ source = ⟨.late,.direct ⟨x,.late⟩⟩ ∨
  source = ⟨.lateClone,.terminal ⟨x,.late⟩⟩

def ActiveHead (role : Role) : Prop := role = .sentinel ∨ role = .early ∨ role = .late

theorem ActiveHead.real {role : Role} (active : ActiveHead role) : role.real = true := by
  rcases active with rfl | rfl | rfl <;> rfl

private theorem registered_active (C : Context geometry) {x y : Fin n} {d : ℝ≥0}
    (writer : Writer C x d) (usable : ActiveDonor x writer.source)
    {body : Fin geometry.bodyCount} (tail : BodySite geometry body x) (head : BodySite geometry body y)
    (i : Fin m) (edge : Incident (graph es) i x ((input es).get i).weight y)
    {role : Role} (target : ActiveHead role) :
    NativeRoles.attach (input es) i x y edge writer.source ⟨role,.scalar target.real⟩ ∈
      NativeRoles.operations (input es) (cache geometry) C.factor := by
  apply NativeRoles.directed_mem_operations (cache geometry) C.factor i edge
  have inside := NativeRoles.interior_of_body (cache := cache geometry) tail.1 head.1 tail.2 head.2
  simp only [NativeRoles.directed, inside, ite_true]
  apply List.mem_append_right _
  apply List.mem_flatMap.mpr
  refine ⟨writer.source,?_,List.mem_map.mpr ⟨⟨role,.scalar target.real⟩,?_,rfl⟩⟩
  · change writer.source ∈
      ([⟨.sentinel,.direct ⟨x,.sentinel⟩⟩,⟨.late,.direct ⟨x,.late⟩⟩,⟨.lateClone,.terminal ⟨x,.late⟩⟩,
        ⟨.receipt,.ready⟩] : List (Source n))
    rcases usable with usable | usable | usable <;> simp [usable]
  · change (⟨role,.scalar target.real⟩ : NativeRoles.Target) ∈
      [⟨.sentinel,.scalar rfl⟩,⟨.early,.scalar rfl⟩,⟨.late,.scalar rfl⟩]
    rcases target with rfl | rfl | rfl <;> simp

def candidate (g : HardeningPipeline.Geometry es p) (d w : ℝ≥0) (a : Address n) : ℝ :=
  (d : ℝ) + w + (NativeRoles.phase (cache g) a).offset

private theorem compiled_batch (C : Context geometry) {x y : Fin n} {d : ℝ≥0}
    (writer : Writer C x d) (i : Fin m) (edge : Incident (graph es) i x ((input es).get i).weight y)
    {role : Role} (effect : NativeRoles.Effect role)
    (compiled : NativeRoles.attach (input es) i x y edge writer.source ⟨role,effect⟩ ∈
      NativeRoles.operations (input es) (cache geometry) C.factor) :
    let op := NativeRoles.attach (input es) i x y edge writer.source ⟨role,effect⟩
    ∃ donor, let b : Batch (graph es) Address.site := ⟨op.tail,donor,[op.row (cache geometry) C.placed]⟩
      b ∈ C.rows.batches ∧ ExteriorWrites.FixedSource b writer.seen.record.1 writer.seen.record.2 d := by
  let op := NativeRoles.attach (input es) i x y edge writer.source ⟨role,effect⟩
  have chosen : ∃ donor, let b : Batch (graph es) Address.site := ⟨op.tail,donor,[op.row (cache geometry) C.placed]⟩
      op.batch (cache geometry) C.placed C.ready = some b ∧
        ExteriorWrites.FixedSource b writer.seen.record.1 writer.seen.record.2 d := by
    rcases writer.raw with ⟨mode,raw⟩ | ⟨mode,raw⟩
    · refine ⟨.direct (Address.index ⟨x,writer.clock⟩).val,?_,?_⟩
      · simp only [op,NativeRoles.Operation.batch,NativeRoles.attach,mode]
      · exact ExteriorWrites.direct_source _ _ _ _ (congrArg Donor.direct writer.seen.address.symm) raw
    · refine ⟨.terminal (Address.index ⟨x,writer.clock⟩).val,?_,?_⟩
      · simp only [op,NativeRoles.Operation.batch,NativeRoles.attach,mode]
      · exact ExteriorWrites.terminal_source _ _ _ _ (congrArg Donor.terminal writer.seen.address.symm) raw
  obtain ⟨donor,defined,fixed⟩ := chosen
  let b : Batch (graph es) Address.site := ⟨op.tail,donor,[op.row (cache geometry) C.placed]⟩
  refine ⟨donor,?_,fixed⟩
  change b ∈ (NativeRoles.operations _ _ _).filterMap _ ++ _
  exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨op,compiled,defined⟩)

private theorem compiled_offer (C : Context geometry) {x y : Fin n} {d : ℝ≥0}
    (writer : Writer C x d) (i : Fin m) (edge : Incident (graph es) i x ((input es).get i).weight y)
    {role : Role} (actual : role.real = true)
    (compiled : NativeRoles.attach (input es) i x y edge writer.source ⟨role,.scalar actual⟩ ∈
      NativeRoles.operations (input es) (cache geometry) C.factor) :
    let a : Address n := ⟨y,role⟩
    let dest := NativeRoles.fire (cache geometry) C.placed a
    let loc := writer.seen.rootRun.job.location
    ProxyCalendar.emit writer.seen.record.1 dest (candidate geometry d ((input es).get i).weight a)
      (fun _ => writer.seen.sample.reading.cut (loc.address (loc.ports.destination dest))) ∈ writer.seen.rootRun.after.offers := by
  let op := NativeRoles.attach (input es) i x y edge writer.source ⟨role,.scalar actual⟩
  obtain ⟨donor,installed,fixed⟩ := compiled_batch C writer i edge (.scalar actual) compiled
  let row := op.row (cache geometry) C.placed
  let b : Batch (graph es) Address.site := ⟨op.tail,donor,[row]⟩
  have archived := executed_offers C.rows C.seeds C.jobs (initial (s := s)) writer.seen.rootRun writer.seen.opened
  exact archived writer.seen.sample writer.seen.archived b installed d fixed row (List.mem_singleton_self _) _ _ rfl

/-- Literal registered active offer on a tight interior numbered edge,
retaining the sender's actual native cut even if the head already fired. -/
theorem active_offer (C : Context geometry) {x y : Fin n} {d : ℝ≥0}
    (writer : Writer C x d) (usable : ActiveDonor x writer.source)
    {body : Fin geometry.bodyCount} (tail : BodySite geometry body x) (head : BodySite geometry body y)
    (i : Fin m) (edge : Incident (graph es) i x ((input es).get i).weight y)
    {role : Role} (target : ActiveHead role) :
    let a : Address n := ⟨y,role⟩
    let dest := NativeRoles.fire (cache geometry) C.placed a
    let loc := writer.seen.rootRun.job.location
    ProxyCalendar.emit writer.seen.record.1 dest (candidate geometry d ((input es).get i).weight a)
      (fun _ => writer.seen.sample.reading.cut (loc.address (loc.ports.destination dest))) ∈ writer.seen.rootRun.after.offers :=
  compiled_offer C writer i edge target.real (registered_active C writer usable tail head i edge target)

/-- The actual proposal uses the compiled destination template and
the sender's own archived LCA cut at that destination. -/
def offer {C : Context geometry} {a : Address n} (writer : Seen C a) (head : Address n) (price : ℝ) : Offer :=
  let loc := writer.rootRun.job.location
  let target := NativeRoles.fire (cache geometry) C.placed head
  ProxyCalendar.emit writer.record.1 target price (fun _ => writer.sample.reading.cut (loc.address (loc.ports.destination target)))

/-- A proved scalar row of a concrete fixed-source batch is archived
with that actual sender's native frontier. This also covers a host wake
whose scalar does not traverse an original edge. -/
theorem recorded_scalar (C : Context geometry) {a head : Address n} (sender : Seen C a)
    (b : Batch (graph es) Address.site) (installed : b ∈ C.rows.batches)
    (d : ℝ≥0) (fixed : ExteriorWrites.FixedSource b sender.record.1 sender.record.2 d)
    (r : Row (graph es) Address.site b.ticket) (registered : r ∈ b.rows) (price : ℝ)
    (literal : RegisteredReceivers.intended d r = some (NativeRoles.fire (cache geometry) C.placed head,price)) :
    offer sender head price ∈ sender.rootRun.after.offers :=
  executed_offers C.rows C.seeds C.jobs (initial (s := s)) sender.rootRun sender.opened
    sender.sample sender.archived b installed d fixed r registered _ price literal

/-- The caller owes a placement payment only in the shared-root case.
The typing premise relates the receiver's one allocated address to the
physical leaf selected by the job. -/
inductive ClockPlacement (C : Context geometry) {a : Address n} (writer : Seen C a) (head : Address n) (limit : ℝ) : Prop
  | later (forward : C.placed.root a < C.placed.root head)
  | shared (same : C.placed.root head = C.placed.root a)
      (positive : Nonnegative writer.rootRun.job.tree) (distinct : a ≠ head)
      (allocated : ∀ site, writer.rootRun.job.location.handle site = some head → writer.rootRun.job.location.address head = site)
      (paid : writer.record.1.key + barrier writer.sample.reading.address
        (writer.rootRun.job.location.address head) ≤ limit)

private theorem retaining {C : Context geometry} {a : Address n} (writer : Seen C a) {offer : Offer}
    (stored : offer ∈ writer.rootRun.after.offers) : offer ∈ C.run.book.offers :=
  (NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) writer.rootRun writer.opened).2.2.2.offer _ stored

private theorem activated_root {C : Context geometry} {a : Address n} (writer : Seen C a) :
    GraphForest.rootEnabled C.seeds C.run.book (C.placed.root a) = true := by
  have entered := NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) writer.rootRun writer.opened
  rw [← writer.home]
  apply (GraphActivation.enabled_iff ..).mpr
  rcases entered.2.2.1 with seed | ⟨prior,stored,dest,stamp⟩
  · exact .inl seed
  · have goes : GraphActivation.Extension writer.rootRun.before writer.rootRun.after := by
      rw [entered.2.1]
      exact (writer.rootRun.job.origin C.rows writer.rootRun.before).1
    exact .inr ⟨prior,entered.2.2.2.offer _ (goes.offer _ stored),dest,stamp⟩

private theorem opening_quote (address : Nat) (forcing : ℝ) (archive : List Offer) (o : Offer)
    (inside : o ∈ archive) (actual : o.destination = address) :
    ScalarExecution.current address forcing archive ≤ o.scalar := by
  induction archive with
  | nil => contradiction
  | cons first tail ih =>
    rw [ScalarExecution.current]
    rcases List.mem_cons.mp inside with rfl | old
    · rw [ite_eq_left actual]
      exact min_le_left _ _
    · split
      · exact (min_le_right _ _).trans (ih old)
      · exact ih old

private theorem destination_address {C : Context geometry} (r : Executed (Address n) (Address n))
    (opened : r ∈ C.run.opened) (a : Address n) :
    r.job.location.ports.destination (NativeRoles.fire (cache geometry) C.placed a) = a := by
  obtain ⟨bottom,ports⟩ := C.ports r.job
    (NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) r opened).1
  rw [ports]
  exact NativeRoles.Address.decode_index s a

private theorem template_index {C : Context geometry} (r : Executed (Address n) (Address n))
    (opened : r ∈ C.run.opened) (a : Address n) :
    (r.job.location.ports.template a).address = a.index.val := by
  obtain ⟨bottom,ports⟩ := C.ports r.job
    (NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) r opened).1
  rw [ports]
  rfl

private theorem template_injective {C : Context geometry} (r : Executed (Address n) (Address n))
    (opened : r ∈ C.run.opened) :
    Function.Injective (fun a => (r.job.location.ports.template a).address) := by
  intro a b same
  change (r.job.location.ports.template a).address = (r.job.location.ports.template b).address at same
  rw [template_index r opened a,template_index r opened b] at same
  exact Address.index_injective (Fin.ext same)

/-- A real earlier offer is a valid quote when a cold recipient root
opens. The ordered forest and actual per-address key updates give the
recipient's bound without a presupposed callback. -/
private theorem later_clock {C : Context geometry} {a head : Address n} (writer : Seen C a)
    (price : ℝ) (stored : offer writer head price ∈ writer.rootRun.after.offers)
    (forward : C.placed.root a < C.placed.root head) (cover : CoversSite C head) :
    ∃ receiver : Seen C head, receiver.record.1.key ≤ price := by
  let o := offer writer head price
  have activated : GraphForest.rootEnabled C.seeds C.run.book (C.placed.root head) = true := by
    apply (GraphActivation.enabled_iff ..).mpr
    exact .inr ⟨o,retaining writer stored,rfl,by change writer.record.1.root < _; rwa [writer.root]⟩
  obtain ⟨receiver⟩ := NativeSelectedPaths.seen_of_enabled C head cover activated
  let r := receiver.rootRun
  have previous : o.sourceRoot < r.job.id := by
    change writer.record.1.root < r.job.id
    rwa [writer.root,receiver.home]
  have included := NativeHostWake.received_at_open C.rows C.seeds C.jobs C.ordered (initial (s := s)) o
    (retaining writer stored) r receiver.opened previous
  have matchRoot : o.targetRoot = r.job.id := receiver.home.symm
  have destination : o.destination = (r.job.location.ports.template head).address :=
    (template_index r receiver.opened head).symm
  have upper : r.job.quote r.before head ≤ o.scalar :=
    opening_quote _ _ _ o (List.mem_filter.mpr ⟨included,beq_iff_eq.mpr matchRoot⟩) destination
  have stamped : o.scalar = price := by
    have roots : writer.record.1.root ≠ C.placed.root head := writer.root.trans_ne (Nat.ne_of_lt forward)
    change (if writer.record.1.root = C.placed.root head then _ else _) = price
    rw [ite_eq_right roots]
  have actual := NativeEntryRelease.executed_result C.rows C.seeds C.jobs (initial (s := s)) r receiver.opened
  have fired : receiver.record.1 ∈ (r.job.run C.rows r.before).fires := by
    change receiver.record.1 ∈ (r.job.run C.rows r.before).result.2.map NativeSchedule.Reading.event
    rw [← actual]
    exact receiver.firing
  have latest := NativeHostWake.callback_upper C.rows r.job r.before fired head
    (receiver.address.trans destination) (template_injective r receiver.opened)
  exact ⟨receiver,(latest.trans upper).trans_eq stamped⟩

private theorem actual_handle {C : Context geometry} {a : Address n} (seen : Seen C a)
    (r : Executed (Address n) (Address n)) (same : seen.rootRun = r) :
    r.job.location.handle (NativeSeenPrices.inJob seen r same).reading.address = some a := by
  cases same
  exact seen.logged.assigned.trans (congrArg some seen.handle)

private theorem local_clock {C : Context geometry} {a head : Address n} (writer : Seen C a)
    (price limit : ℝ) (stored : offer writer head price ∈ writer.rootRun.after.offers)
    (same : C.placed.root head = C.placed.root a) (positive : Nonnegative writer.rootRun.job.tree)
    (distinct : a ≠ head)
    (allocated : ∀ site, writer.rootRun.job.location.handle site = some head → writer.rootRun.job.location.address head = site)
    (paid : writer.record.1.key + barrier writer.sample.reading.address
      (writer.rootRun.job.location.address head) ≤ limit)
    (value : price ≤ limit) (cover : CoversSite C head) :
    ∃ receiver : Seen C head, receiver.record.1.key ≤ limit := by
  obtain ⟨receiver⟩ := NativeSelectedPaths.seen_of_enabled C head cover (same.symm ▸ activated_root writer)
  let r := writer.rootRun
  let reading := writer.sample.reading
  let equality := NativeSeenPrices.shared_job writer receiver same
  let sampled := NativeSeenPrices.inJob receiver r equality
  have observed := NativeSeenPrices.inJob_mem receiver r equality
  have exactEvent := NativeSeenPrices.inJob_event receiver r equality
  have matched : r.job.location.handle sampled.reading.address = some head := actual_handle receiver r equality
  have addr : r.job.location.address head = sampled.reading.address := allocated sampled.reading.address matched
  have different : reading.address ≠ sampled.reading.address := by
    intro equal
    have first := writer.logged.assigned.trans (congrArg some writer.handle)
    change r.job.location.handle reading.address = some a at first
    rw [equal,matched] at first
    exact distinct (Option.some.inj first).symm
  let target := NativeRoles.fire (cache geometry) C.placed head
  have home : target.root = r.job.id := same.trans writer.home.symm
  have targetAddr : target.address = sampled.reading.event.address := by
    rw [exactEvent,receiver.address]
    rfl
  have exactOffer : ProxyCalendar.emit reading.event target price (fun _ => reading.cut sampled.reading.address) ∈
      r.after.offers := by
    have whereTo : r.job.location.ports.destination target = head := destination_address r writer.opened head
    change ProxyCalendar.emit reading.event target price
      (fun _ => reading.cut (r.job.location.address (r.job.location.ports.destination target))) ∈ r.after.offers at stored
    rwa [whereTo,addr] at stored
  have registered : NativePrices.Registered r.job.location.ports C.rows := by
    obtain ⟨bottom,ports⟩ := C.ports r.job
      (NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) r writer.opened).1
    rw [ports]
    exact NativeRoles.compile_registered geometry C.factor C.placed C.ready r.job.id bottom
  have firstRead := NativeEntryRelease.reading_archived C.rows C.seeds C.jobs (initial (s := s))
    r writer.opened writer.sample writer.archived
  have laterRead := NativeEntryRelease.reading_archived C.rows C.seeds C.jobs (initial (s := s))
    r writer.opened sampled observed
  have actual := NativeEntryRelease.executed_result C.rows C.seeds C.jobs (initial (s := s)) r writer.opened
  change reading ∈ r.result.2 at firstRead
  change sampled.reading ∈ r.result.2 at laterRead
  rw [actual] at firstRead laterRead
  have savedAfter : ProxyCalendar.emit reading.event target price (fun _ => reading.cut sampled.reading.address) ∈
      (r.job.run C.rows r.before).after.offers := by
    change _ ∈ r.result.1.book.offers at exactOffer
    rwa [actual] at exactOffer
  have bound : reading.event.key + barrier reading.address (r.job.location.address head) ≤ limit := paid
  rw [addr] at bound
  have deadline := NativeChronology.proxy_deadline C.rows r.job r.before registered
    (template_injective r writer.opened) positive firstRead firstRead laterRead le_rfl different target home targetAddr
    price limit bound value savedAfter
  exact ⟨receiver,by rwa [exactEvent] at deadline⟩

/-- From a literal scalar offer and a paid placement, the native recipient
is actually visited by its deadline. The shared-root branch covers both
a pending receiver and one that has already fired. -/
theorem seen_of_offer (C : Context geometry) {a head : Address n} (writer : Seen C a)
    (price limit : ℝ) (stored : offer writer head price ∈ writer.rootRun.after.offers)
    (value : price ≤ limit) (placement : ClockPlacement C writer head limit) (cover : CoversSite C head) :
    ∃ receiver : Seen C head, receiver.record.1.key ≤ limit := by
  cases placement with
  | later forward =>
    obtain ⟨receiver,key⟩ := later_clock writer price stored forward cover
    exact ⟨receiver,key.trans value⟩
  | shared same nonnegative different allocated paid =>
    exact local_clock writer price limit stored same nonnegative different allocated paid value cover

/-- A concrete active J or H step secures a real timely high sentinel
or E/H terminal clock on its original numbered tight body incidence. -/
theorem observe_active (C : Context geometry) {x y : Fin n} {d : ℝ≥0}
    (writer : Writer C x d) (usable : ActiveDonor x writer.source)
    {body : Fin geometry.bodyCount} (tail : BodySite geometry body x) (head : BodySite geometry body y)
    (i : Fin m) (edge : Incident (graph es) i x ((input es).get i).weight y)
    {role : Role} (target : ActiveHead role) (limit : ℝ)
    (price : candidate geometry d ((input es).get i).weight ⟨y,role⟩ ≤ limit)
    (placement : ClockPlacement C writer.seen ⟨y,role⟩ limit)
    (cover : CoversSite C ⟨y,role⟩) :
    ∃ receiver : Seen C ⟨y,role⟩, receiver.record.1.key ≤ limit :=
  seen_of_offer C writer.seen _ limit (active_offer C writer usable tail head i edge target) price placement cover

/-- The paid raw ticket is exact at this real head. Payment uses its
static lower baseline, so this also applies to an observation whose
actual key was obtained before the current proof step. -/
theorem read_paid_ticket (C : Context geometry) {head : Address n} (receiver : Seen C head)
    (dist : Fin n → ℝ≥0) (metric : ∀ x, IsDistance (graph es) s x (dist x))
    (calibration : NativeSeenPrices.Calibrated C dist metric)
    (program : NativePassiveReceipts.Program C.rows s)
    (closed : ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, program.Paid r.job.location o)
    (ticket : Address n) (chosen : RawRetirement.Protected program.seed program.leg ticket)
    (due : let loc := receiver.rootRun.job.location
      loc.ports.ticketRoot ticket < loc.ports.root ∨
        (loc.ports.ticketRoot ticket = loc.ports.root ∧
          loc.ports.adjust ticket (program.truth ticket) + barrier (loc.address (loc.ports.ticket ticket))
            receiver.sample.reading.address ≤
          (NativeRoles.baselines geometry dist metric).baseline head.index.val)) :
    receiver.record.2.bank.done ticket = some (dist ticket.site) := by
  let r := receiver.rootRun
  let plan := NativePhysicalCalendar.compile r.job.location C.rows (r.job.layout r.before)
    (r.job.opening r.before) (r.job.cap r.before) (r.job.window_bounds r.before)
  have archive := NativeEntryRelease.reading_archived C.rows C.seeds C.jobs (initial (s := s))
    r receiver.opened receiver.sample receiver.archived
  have actual := NativeEntryRelease.executed_result C.rows C.seeds C.jobs (initial (s := s)) r receiver.opened
  change receiver.sample.reading ∈ r.result.2 at archive
  rw [actual] at archive
  have positioned := NativeSchedule.positioned plan r.before.next (r.job.initial r.before) receiver.sample.reading archive
  have lower := NativeSeenPrices.lower C dist metric calibration receiver
  have admissible : NativePassiveReceipts.admits r.job.location receiver.sample ticket (program.truth ticket) :=
    NativePhysicalCalendar.gate_deadline r.job.location positioned
      (due.elim Or.inl (fun h => .inr ⟨h.1,h.2.trans lower⟩))
  have adjust (job : Job (Address n) (Address n)) (found : job ∈ C.jobs) :
      ∀ x, Monotone (job.location.ports.adjust x) := by
    obtain ⟨bottom,ports⟩ := C.ports job found
    rw [ports]
    exact fun x => NativeRoles.adjusted_mono (cache geometry) bottom x
  have history := NativePassiveReceipts.forest_exact program C.seeds C.jobs (initial (s := s))
    (NativePassiveReceipts.initial_good program (hard s) rfl) adjust closed
  have done := (history.2 r receiver.opened receiver.sample receiver.archived).2 ticket chosen admissible
  have exactPrice : program.truth ticket = dist ticket.site :=
    le_antisymm ((program.metric ticket).2 _ (metric ticket.site).1)
      ((metric ticket.site).2 _ (program.metric ticket).1)
  exact exactPrice ▸ done

/-- The actual active edge reaches a real timely head and reads its
paid protected ticket exactly. For H the ticket can be its distinct
terminal clone, and for J it can be the particular passive receipt
which the next proxy uses. -/
theorem observe_active_paid (C : Context geometry) {x y : Fin n} {d : ℝ≥0}
    (writer : Writer C x d) (usable : ActiveDonor x writer.source)
    {body : Fin geometry.bodyCount} (tail : BodySite geometry body x) (head : BodySite geometry body y)
    (i : Fin m) (edge : Incident (graph es) i x ((input es).get i).weight y)
    {role : Role} (target : ActiveHead role) (limit : ℝ)
    (value : candidate geometry d ((input es).get i).weight ⟨y,role⟩ ≤ limit)
    (placement : ClockPlacement C writer.seen ⟨y,role⟩ limit) (cover : CoversSite C ⟨y,role⟩)
    (dist : Fin n → ℝ≥0) (metric : ∀ u, IsDistance (graph es) s u (dist u))
    (calibration : NativeSeenPrices.Calibrated C dist metric)
    (program : NativePassiveReceipts.Program C.rows s)
    (closed : ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, program.Paid r.job.location o)
    (ticket : Address n) (chosen : RawRetirement.Protected program.seed program.leg ticket)
    (due : ∀ receiver : Seen C ⟨y,role⟩, let loc := receiver.rootRun.job.location
      loc.ports.ticketRoot ticket < loc.ports.root ∨
        (loc.ports.ticketRoot ticket = loc.ports.root ∧
          loc.ports.adjust ticket (program.truth ticket) + barrier (loc.address (loc.ports.ticket ticket))
            receiver.sample.reading.address ≤
          (NativeRoles.baselines geometry dist metric).baseline (Address.index ⟨y,role⟩).val)) :
    ∃ receiver : Seen C ⟨y,role⟩, receiver.record.1.key ≤ limit ∧
      receiver.record.2.bank.done ticket = some (dist ticket.site) := by
  obtain ⟨receiver,upper⟩ := observe_active C writer usable tail head i edge target limit value placement cover
  exact ⟨receiver,upper,read_paid_ticket C receiver dist metric calibration program closed ticket chosen (due receiver)⟩

private theorem exterior_clock_row (C : Context geometry) {x y : Fin n} {d : ℝ≥0}
    (writer : Writer C x d) (i : Fin m) (edge : Incident (graph es) i x ((input es).get i).weight y)
    (outside : NativeRoles.Boundary (cache geometry) x y) (soft : ((cache geometry).get y).hard = false)
    (eligible : NativeExteriorWriters.Eligible writer y ((input es).get i).weight)
    {role : Role} (target : ActiveHead role) :
    NativeRoles.attach (input es) i x y edge writer.source ⟨role,.scalar target.real⟩ ∈
      NativeRoles.operations (input es) (cache geometry) C.factor := by
  apply NativeRoles.directed_mem_operations (cache geometry) C.factor i edge
  unfold NativeRoles.Boundary at outside
  simp only [NativeRoles.directed,outside,Bool.false_eq_true,ite_false]
  apply List.mem_flatMap.mpr
  refine ⟨writer.source,eligible,List.mem_map.mpr ⟨⟨role,.scalar target.real⟩,?_,rfl⟩⟩
  change (⟨role,.scalar target.real⟩ : NativeRoles.Target) ∈ if ((cache geometry).get y).hard then
      [⟨.hard,.write .direct⟩,⟨.hard,.scalar rfl⟩]
    else [⟨.entry,.write .receipt⟩,⟨.entry,.write .exterior⟩,⟨.sentinel,.write .direct⟩,
      ⟨.early,.write .direct⟩,⟨.late,.write .direct⟩,⟨.sentinel,.scalar rfl⟩,⟨.early,.scalar rfl⟩,⟨.late,.scalar rfl⟩]
  rcases target with rfl | rfl | rfl <;> simp [soft]

private theorem exterior_raw_row (C : Context geometry) {x y : Fin n} {d : ℝ≥0}
    (writer : Writer C x d) (i : Fin m) (edge : Incident (graph es) i x ((input es).get i).weight y)
    (outside : NativeRoles.Boundary (cache geometry) x y) (soft : ((cache geometry).get y).hard = false)
    (eligible : NativeExteriorWriters.Eligible writer y ((input es).get i).weight)
    {role : Role} (target : ActiveHead role) :
    NativeRoles.attach (input es) i x y edge writer.source ⟨role,.write .direct⟩ ∈
      NativeRoles.operations (input es) (cache geometry) C.factor := by
  have rows := NativeRoles.exterior_soft_slots (cache geometry) C.factor i x y edge outside soft eligible
  apply NativeRoles.directed_mem_operations (cache geometry) C.factor i edge
  rcases target with rfl | rfl | rfl
  · exact rows.2.2.1
  · exact rows.2.2.2.1
  · exact rows.2.2.2.2

private theorem strict_serial {C : Context geometry} {a head : Address n}
    (writer : Seen C a) (receiver : Seen C head) {limit : ℝ}
    (placement : ClockPlacement C writer head limit)
    (dist : Fin n → ℝ≥0) (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (calibration : NativeSeenPrices.Calibrated C dist metric)
    (separate : C.placed.root head = C.placed.root a →
       writer.record.1.key + barrier writer.sample.reading.address (writer.rootRun.job.location.address head) <
         (NativeRoles.baselines geometry dist metric).baseline head.index.val) :
    writer.record.1.serial < receiver.record.1.serial := by
  cases placement with
  | later forward =>
    exact NativeRootReceipts.cross_serial C.rows C.seeds C.jobs C.ordered (initial (s := s))
      writer.opened receiver.opened (by rwa [writer.home,receiver.home]) writer.firing receiver.firing
  | shared same nonnegative _ allocated _ =>
    apply NativeSeenPrices.writer_precedes C dist metric calibration writer receiver same nonnegative
    have atHead := actual_handle receiver writer.rootRun (NativeSeenPrices.shared_job writer receiver same)
    rw [← allocated _ atHead]
    exact separate same

/-- A true exterior donor can start a zero-suffix J/E/H role with its
direct original raw value. A same-root strict placement margin prevents
the receiver from consuming its direct slot before the writer. -/
theorem observe_exterior_direct (C : Context geometry) {x y : Fin n} {d : ℝ≥0}
    (writer : Writer C x d) (i : Fin m) (edge : Incident (graph es) i x ((input es).get i).weight y)
    (outside : NativeRoles.Boundary (cache geometry) x y) (soft : ((cache geometry).get y).hard = false)
    (eligible : NativeExteriorWriters.Eligible writer y ((input es).get i).weight)
    {role : Role} (target : ActiveHead role) (limit : ℝ)
    (value : candidate geometry d ((input es).get i).weight ⟨y,role⟩ ≤ limit)
    (placement : ClockPlacement C writer.seen ⟨y,role⟩ limit) (cover : CoversSite C ⟨y,role⟩)
    (tight : IsDistance (graph es) s y (d+((input es).get i).weight))
    (dist : Fin n → ℝ≥0) (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (calibration : NativeSeenPrices.Calibrated C dist metric)
    (separate : C.placed.root ⟨y,role⟩ = C.placed.root ⟨x,writer.clock⟩ →
       writer.seen.record.1.key + barrier writer.seen.sample.reading.address (writer.seen.rootRun.job.location.address ⟨y,role⟩) <
         (NativeRoles.baselines geometry dist metric).baseline (Address.index ⟨y,role⟩).val) :
    ∃ receiver : Seen C ⟨y,role⟩, receiver.record.1.key ≤ limit ∧
      receiver.record.2.direct ⟨y,role⟩ = some (d+((input es).get i).weight) := by
  have sent := compiled_offer C writer i edge target.real (exterior_clock_row C writer i edge outside soft eligible target)
  obtain ⟨receiver,upper⟩ := seen_of_offer C writer.seen _ limit sent value placement cover
  obtain ⟨donor,installed,fixed⟩ := compiled_batch C writer i edge (.write .direct)
    (exterior_raw_row C writer i edge outside soft eligible target)
  let op := NativeRoles.attach (input es) i x y edge writer.source ⟨role,.write .direct⟩
  let batch : Batch (graph es) Address.site := ⟨op.tail,donor,[op.row (cache geometry) C.placed]⟩
  have written : DirectReceipts.Written C.rows writer.seen.record ⟨y,role⟩ .direct (d+((input es).get i).weight) :=
    ⟨batch,installed,d,fixed,i,_,edge,List.mem_singleton_self _,rfl⟩
  have earlier := strict_serial writer.seen receiver placement dist metric calibration separate
  exact ⟨receiver,upper,NativeRootReceipts.exact_later C.rows C.seeds C.jobs s (hard s) rfl
    writer.seen.record receiver.record writer.seen.logged.sample receiver.logged.sample earlier
    ⟨y,role⟩ .direct _ written tight⟩

private theorem hard_baseline (dist : Fin n → ℝ≥0) (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (y : Fin n) :
    (NativeRoles.baselines geometry dist metric).baseline (hard y).index.val = (dist y : ℝ) := by
  unfold RoleBaselines.Model.baseline NativeRoles.baselines
  simp only [NativeRoles.Address.decode_index]
  rfl

/-- The actual scalar reaches the hard station at its exact clock and
its exact original direct value. In a shared root the strict physical
margin forces the hard receiver to observe after its true writer. -/
theorem observe_exterior_hard (C : Context geometry) {x y : Fin n} {d : ℝ≥0}
    (writer : Writer C x d) (i : Fin m) (edge : Incident (graph es) i x ((input es).get i).weight y)
    (hardY : ((cache geometry).get y).hard = true)
    (eligible : NativeExteriorWriters.Eligible writer y ((input es).get i).weight)
    (tight : IsDistance (graph es) s y (d+((input es).get i).weight))
    (dist : Fin n → ℝ≥0) (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (calibration : NativeSeenPrices.Calibrated C dist metric)
    (placement : ClockPlacement C writer.seen (hard y) (dist y : ℝ))
    (cover : CoversSite C (hard y))
    (separate : C.placed.root (hard y) = C.placed.root ⟨x,writer.clock⟩ →
       writer.seen.record.1.key + barrier writer.seen.sample.reading.address (writer.seen.rootRun.job.location.address (hard y)) <
         (dist y : ℝ)) :
    (∃ receiver : Seen C (hard y), receiver.record.1.key = (dist y : ℝ) ∧
      receiver.record.2.direct (hard y) = some (dist y)) ∧
    C.run.book.physical.direct (hard y) = some (dist y) := by
  have equations : d+((input es).get i).weight = dist y :=
    le_antisymm (tight.2 _ (metric y).1) ((metric y).2 _ tight.1)
  have scalarPrice : candidate geometry d ((input es).get i).weight (hard y) = (dist y : ℝ) := by
    have coerced := congrArg (fun q : ℝ≥0 => (q : ℝ)) equations
    simpa [candidate,hard,NativeRoles.phase,PhysicalBusiness.Phase.offset,NNReal.coe_add] using coerced
  have rows := NativeRoles.exterior_hard_target (cache geometry) C.factor i edge hardY eligible
  have sent := compiled_offer C writer i edge rfl rows.2
  obtain ⟨receiver,upper⟩ := seen_of_offer C writer.seen _ _ sent scalarPrice.le placement cover
  have lower := NativeSeenPrices.lower C dist metric calibration receiver
  rw [hard_baseline (geometry := geometry) dist metric y] at lower
  have earlier := strict_serial writer.seen receiver placement dist metric calibration (by
    rw [hard_baseline (geometry := geometry) dist metric y]
    exact separate)
  have read := NativeExteriorWriters.hard_direct_after C writer i edge hardY eligible receiver earlier tight
  rw [equations] at read
  exact ⟨⟨receiver,le_antisymm upper lower,read.1⟩,read.2⟩

end UndirectedSSSP.NativeActivePropagation
