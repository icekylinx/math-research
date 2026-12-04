import NativeCopiedReadyRows
import NativeCopiedCalibration
import NativeHostWake

/-! Delivery of the scalar produced by the actual first ready consumer.
The ideal sentinel and the earlier emitter may be distinct physical
copies. Cross-root delivery activates a covered cold job; same-root
delivery pays the observed native barrier from the ideal sentinel. -/

noncomputable section
namespace UndirectedSSSP.NativeCopiedProxyTimes

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCopiedSolve (Layout)
open NativeCopiedRows (Copy Registered)
open NativeCopiedAdmission (Seen native jobs Covers Ordered)
open NativeCopiedReceipts (compiled)
open NativeCopiedReadyRows (Scope proxy)
open NativeRootForest (Executed Job)
open NativePhysicalCalendar (Sample)
open ProxyCalendar (Offer)
open ProxyCalendar.ObservedForest (barrier Nonnegative)

variable {n m c r : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {params : Parameters}

abbrev cache (q : mask.Quotient) (params : Parameters) := NativeRoles.table (geometry q params)
abbrev headFire (L : Layout q params c r) (a : Copy q.addresses.size c) := NativeCopiedRows.fire (cache q params) L.placement a
abbrev charge (q : mask.Quotient) (params : Parameters) (row : Registered (HardeningPipeline.edges q.numerical) c) (z : ℝ≥0) :=
  (z : ℝ) + ((HardeningPipeline.edges q.numerical).get row.op.id).weight + (NativeRoles.phase (cache q params) row.op.head).offset

private theorem templates (L : Layout q params c r) {job : Job (Copy q.addresses.size c) (Copy q.addresses.size c)}
    (mem : job ∈ jobs L) : NativeCopiedForest.Templates (cache q params) L.placement job.location.ports := by
  obtain ⟨j,listed,rfl⟩ := List.mem_map.mp mem
  exact L.templates j listed

private theorem injective (L : Layout q params c r) {job : Job (Copy q.addresses.size c) (Copy q.addresses.size c)}
    (mem : job ∈ jobs L) : Function.Injective (fun a => (job.location.ports.template a).address) := by
  intro a b same
  change (job.location.ports.template a).address = (job.location.ports.template b).address at same
  rw [templates L mem a,templates L mem b] at same
  exact Copy.index_injective (Fin.ext same)

private theorem opening_quote (address : Nat) (forcing : ℝ) (archive : List Offer) (o : Offer)
    (inside : o ∈ archive) (atHead : o.destination = address) : ScalarExecution.current address forcing archive ≤ o.scalar := by
  induction archive with
  | nil => contradiction
  | cons first tail ih =>
    rw [ScalarExecution.current]
    rcases List.mem_cons.mp inside with rfl | old
    · rw [ite_eq_left atHead]
      exact min_le_left _ _
    · split
      · exact (min_le_right _ _).trans (ih old)
      · exact ih old

/-- An earlier consumer's literal scalar activates the later root. The
first quote for the physical head is at most its unclamped price and the
observed callback can only lower that quote. -/
theorem cross_offer (L : Layout q params c r) (ordered : Ordered L) {a head : Copy q.addresses.size c}
    (ideal : Seen L a) (past : Sample (Copy q.addresses.size c) (Copy q.addresses.size c) ideal.root.job.tree) (root : past.reading.event.root = L.placement.root a)
    (price : ℝ) (stored : ProxyCalendar.emit past.reading.event (headFire L head) price
      (fun _ => past.reading.cut (ideal.root.job.location.address (ideal.root.job.location.ports.destination (headFire L head)))) ∈
        ideal.root.after.offers) (forward : L.placement.root a < L.placement.root head) (cover : Covers L head) :
    ∃ y : Seen L head, y.record.1.key ≤ price := by
  let o := ProxyCalendar.emit past.reading.event (headFire L head) price
    (fun _ => past.reading.cut (ideal.root.job.location.address (ideal.root.job.location.ports.destination (headFire L head))))
  have retained : o ∈ (native L).book.offers :=
    (NativeRootForest.entered (compiled L) L.seeds (jobs L) (GraphForest.initial L.source) ideal.root ideal.opened).2.2.2.offer _ stored
  have now : GraphForest.rootEnabled L.seeds (native L).book (L.placement.root head) = true := by
    apply (GraphActivation.enabled_iff ..).mpr
    exact .inr ⟨o,retained,rfl,by change past.reading.event.root < _; rwa [root]⟩
  obtain ⟨y⟩ := NativeCopiedAdmission.seen L ordered head cover now
  let run := y.root
  have earlier : o.sourceRoot < run.job.id := by
    change past.reading.event.root < y.root.job.id
    rwa [root,y.home]
  have included := NativeHostWake.received_at_open (compiled L) L.seeds (jobs L) ordered (GraphForest.initial L.source)
    o retained run y.opened earlier
  have member := (NativeRootForest.entered (compiled L) L.seeds (jobs L) (GraphForest.initial L.source) run y.opened).1
  have home : o.targetRoot = run.job.id := y.home.symm
  have address : o.destination = (run.job.location.ports.template head).address := by rw [templates L member]; rfl
  have quote : run.job.quote run.before head ≤ o.scalar :=
    opening_quote _ _ _ o (List.mem_filter.mpr ⟨included,beq_iff_eq.mpr home⟩) address
  have scalar : o.scalar = price := by
    change (if past.reading.event.root = L.placement.root head then _ else _) = price
    rw [ite_eq_right (root.trans_ne (Nat.ne_of_lt forward))]
  have archived := NativeEntryRelease.reading_archived (compiled L) L.seeds (jobs L) (GraphForest.initial L.source)
    run y.opened y.sample y.archived
  have fired : y.record.1 ∈ (run.job.run (compiled L) run.before).fires := by
    change y.record.1 ∈ (run.job.run (compiled L) run.before).result.2.map NativeSchedule.Reading.event
    rw [← NativeEntryRelease.executed_result (compiled L) L.seeds (jobs L) (GraphForest.initial L.source) run y.opened]
    exact List.mem_map.mpr ⟨_,archived,rfl⟩
  have bound := NativeHostWake.callback_upper (compiled L) run.job run.before fired head (y.address.trans address) (injective L member)
  exact ⟨y,(bound.trans quote).trans_eq scalar⟩

/-- The selector is a logical and physical input condition. It includes
neither an emitted offer nor an actual earlier sender. -/
structure Selected (L : Layout q params c r) {a : Copy q.addresses.size c} (ideal : Seen L a)
    (row : Registered (HardeningPipeline.edges q.numerical) c) (z : ℝ≥0) : Prop where
  registered : row ∈ NativeCopiedRows.register (NativeRoles.operations _ (cache q params) params.guard) L.placement L.permits
  ready : row.op.dispatch = .ready
  live : L.placement.live (proxy row) = true
  scope : Scope (cache q params) L.placement a row
  retired : ideal.record.2.bank.done row.tail = some z
  real : row.op.head.role.real = true
  effect : row.op.effect = .scalar real

theorem cross (L : Layout q params c r) (ordered : Ordered L) {a : Copy q.addresses.size c} (ideal : Seen L a)
    (row : Registered (HardeningPipeline.edges q.numerical) c) (z : ℝ≥0) (selection : Selected L ideal row z)
    (forward : L.placement.root a < L.placement.root row.head) (cover : Covers L row.head) :
    ∃ y : Seen L row.head, y.record.1.key ≤ charge q params row z := by
  obtain ⟨past,_,_,root,_,stored⟩ := NativeCopiedReadyRows.earlier L ordered ideal row selection.registered
    selection.ready selection.live selection.scope z selection.retired selection.effect
  exact cross_offer L ordered ideal past root _ stored forward cover

/-- Dense physical target decoding and inverse active tree pointers are
properties of layout installation, before any job is executed. -/
structure Routing (L : Layout q params c r) : Prop where
  decode : ∀ job ∈ jobs L, ∀ a, job.location.ports.destination (headFire L a) = a
  inverse : ∀ job ∈ jobs L, ∀ site a, job.location.handle site = some a → job.location.address a = site
  nonnegative : ∀ job ∈ jobs L, Nonnegative job.tree

private theorem nn {t : MarkTree.Tree ℝ} (positive : CompleteNativeGrid.PositiveWidths t) : Nonnegative t := by
  induction t with
  | vertex => trivial
  | join l w r il ir => exact ⟨positive.1.le,il positive.2.1,ir positive.2.2⟩

theorem calibrated_routing (L : Layout q params c r)
    (positive : ∀ j ∈ L.jobs, CompleteNativeGrid.PositiveWidths j.original.tree)
    (inverse : ∀ j ∈ L.jobs, ∀ site a, j.original.location.handle site = some a → j.original.location.address a = site) :
    Routing (NativeCopiedCalibration.calibrate L positive) := by
  constructor <;> intro job member <;> obtain ⟨x,mem,rfl⟩ := List.mem_map.mp member <;>
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  · exact fun a => Copy.decode_index L.source a
  · exact inverse j.val j.property
  · exact nn (positive j.val j.property)

private theorem registered (L : Layout q params c r) (route : Routing L)
    {job : Job (Copy q.addresses.size c) (Copy q.addresses.size c)} (mem : job ∈ jobs L) :
    NativePrices.Registered job.location.ports (compiled L) := by
  intro batch present row belongs target written _
  obtain ⟨a,rfl⟩ := NativeCopiedRows.targets_actual _ _ _ _ batch present row belongs target written
  change (job.location.ports.template (job.location.ports.destination (headFire L a))).address = a.index.val
  rw [route.decode _ mem,templates L mem]
  rfl

private def inRun {L : Layout q params c r} {a : Copy q.addresses.size c} (x : Seen L a)
    (v : Executed (Copy q.addresses.size c) (Copy q.addresses.size c)) (same : x.root = v) :
    Sample (Copy q.addresses.size c) (Copy q.addresses.size c) v.job.tree := same ▸ x.sample

private theorem transferred {L : Layout q params c r} {a : Copy q.addresses.size c} (x : Seen L a)
    (v : Executed (Copy q.addresses.size c) (Copy q.addresses.size c)) (same : x.root = v) :
    inRun x v same ∈ v.samples ∧ (inRun x v same).reading.event = x.record.1 ∧
    v.job.location.handle (inRun x v same).reading.address = some a := by
  cases same
  exact ⟨x.archived,rfl,x.logged.assigned.trans (congrArg some x.handle)⟩

/-- A literal scalar read from a recorded cut supplies the same local deadline
for direct writes, terminal writes, ready items and host wakes. -/
theorem shared_offer (L : Layout q params c r) (ordered : Ordered L) (route : Routing L)
    {a head : Copy q.addresses.size c} (ideal : Seen L a)
    (past : Sample (Copy q.addresses.size c) (Copy q.addresses.size c) ideal.root.job.tree)
    (archived : past∈ideal.root.samples) (order : past.reading.event.serial≤ideal.record.1.serial)
    (price : ℝ) (stored : ProxyCalendar.emit past.reading.event (headFire L head) price
      (fun _ => past.reading.cut (ideal.root.job.location.address (ideal.root.job.location.ports.destination (headFire L head))))∈
      ideal.root.after.offers)
    (same : L.placement.root a=L.placement.root head) (distinct : a≠head) (cover : Covers L head)
    (limit : ℝ) (paid : ideal.record.1.key+barrier ideal.sample.reading.address (ideal.root.job.location.address head)≤limit)
    (value : price≤limit) : ∃y : Seen L head,y.record.1.key≤limit := by
  obtain ⟨y⟩ := NativeCopiedAdmission.seen L ordered head cover (same ▸ ideal.enabled)
  let run := ideal.root
  have mem := (NativeRootForest.entered (compiled L) L.seeds (jobs L) (GraphForest.initial L.source) run ideal.opened).1
  have equality := ideal.shared ordered y same
  let sampled := inRun y run equality
  obtain ⟨observed,event,atHead⟩ := transferred y run equality
  have address : run.job.location.address head = sampled.reading.address := route.inverse _ mem _ _ atHead
  have different : ideal.sample.reading.address ≠ sampled.reading.address := by
    intro eq
    have start := ideal.logged.assigned.trans (congrArg some ideal.handle)
    change run.job.location.handle ideal.sample.reading.address = some a at start
    rw [eq,atHead] at start
    exact distinct (Option.some.inj start).symm
  let target := headFire L head
  have home : target.root = run.job.id := same.symm.trans ideal.home.symm
  have destination : target.address = sampled.reading.event.address := by
    change head.index.val = (inRun y run equality).reading.event.address
    rw [event,y.address]
  have loc : run.job.location.ports.destination target = head := route.decode _ mem _
  change ProxyCalendar.emit past.reading.event target price (fun _ => past.reading.cut
    (run.job.location.address (run.job.location.ports.destination target))) ∈ run.after.offers at stored
  rw [loc,address] at stored
  let env := GraphForest.initial (A := Copy q.addresses.size c) L.source
  have readings := NativeEntryRelease.reading_archived (compiled L) L.seeds (jobs L) env run ideal.opened
  have first := readings past archived
  have current := readings ideal.sample ideal.archived
  have reader := readings sampled observed
  have actual := NativeEntryRelease.executed_result (compiled L) L.seeds (jobs L) env run ideal.opened
  change past.reading ∈ run.result.2 at first
  change ideal.sample.reading ∈ run.result.2 at current
  change sampled.reading ∈ run.result.2 at reader
  change _ ∈ run.result.1.book.offers at stored
  rw [actual] at first current reader stored
  change ideal.record.1.key + barrier ideal.sample.reading.address (run.job.location.address head) ≤ limit at paid
  rw [address] at paid
  have bound := NativeChronology.proxy_deadline (compiled L) run.job run.before (registered L route mem)
    (injective L mem) (route.nonnegative _ mem) first current reader order different target home destination
    price limit paid value stored
  exact ⟨y,by change (inRun y run equality).reading.event.key ≤ limit at bound; rwa [event] at bound⟩

/-- The receiver may already have fired when the compatible sentinel
runs. If it still needs the scalar, the first consumer's archived cut is
no later than the ideal cut and is paid by the same geometric unit. -/
theorem shared (L : Layout q params c r) (ordered : Ordered L) (route : Routing L) {a : Copy q.addresses.size c}
    (ideal : Seen L a) (row : Registered (HardeningPipeline.edges q.numerical) c) (z : ℝ≥0) (selection : Selected L ideal row z)
    (same : L.placement.root a = L.placement.root row.head) (distinct : a ≠ row.head) (cover : Covers L row.head)
    (limit : ℝ) (paid : ideal.record.1.key + barrier ideal.sample.reading.address (ideal.root.job.location.address row.head) ≤ limit)
    (value : charge q params row z ≤ limit) : ∃ y : Seen L row.head, y.record.1.key ≤ limit := by
  obtain ⟨past,archived,order,_,_,stored⟩ := NativeCopiedReadyRows.earlier L ordered ideal row selection.registered
    selection.ready selection.live selection.scope z selection.retired selection.effect
  exact shared_offer L ordered route ideal past archived order (charge q params row z) stored same distinct cover limit paid value

/-- Paper clock payment cases for a selected once-only physical row.
Both alternatives produce an archived observation of the real target. -/
theorem deliver (L : Layout q params c r) (ordered : Ordered L) (route : Routing L) {a : Copy q.addresses.size c}
    (ideal : Seen L a) (row : Registered (HardeningPipeline.edges q.numerical) c) (z : ℝ≥0) (selection : Selected L ideal row z)
    (cover : Covers L row.head) (limit : ℝ) (value : charge q params row z ≤ limit)
    (placement : L.placement.root a < L.placement.root row.head ∨
      (L.placement.root a = L.placement.root row.head ∧ a ≠ row.head ∧ ideal.record.1.key +
        barrier ideal.sample.reading.address (ideal.root.job.location.address row.head) ≤ limit)) :
    ∃ y : Seen L row.head, y.record.1.key ≤ limit := by
  rcases placement with forward | ⟨same,distinct,paid⟩
  · obtain ⟨y,due⟩ := cross L ordered ideal row z selection forward cover
    exact ⟨y,due.trans value⟩
  · exact shared L ordered route ideal row z selection same distinct cover limit paid value

end UndirectedSSSP.NativeCopiedProxyTimes
