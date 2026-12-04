import NativeCopiedReceipts
import CompleteNativeGrid
import NativeJobChronology
import NativeOldRegistration

/-! A covered copy in a cold root is reached by the scalar emitted by a
numbered, installed row. Within one root the actual chronological barrier
gives the serial order of its two samples. Both rules retain the full
clock and memory copy when reading an exact physical write. -/

noncomputable section

namespace UndirectedSSSP.NativeCopiedAdmission

open scoped NNReal
open NativeRoles (Edges Table)
open NativeCopiedRows (Copy Placement Registered)
open NativeCopiedReceipts (Callback Potential compiled finalBook)
open NativeGroupedSolve (Parameters geometry)
open NativeCopiedSolve (Layout)
open ExecutableFrontend (InputEdges SourceMask)
open NativeRootForest (Job Executed)
open NativePhysicalCalendar (Sample Logged)
open PhysicalBusiness (Body Order)
open ClosedPhysicalRoot (Book)
open ProxyCalendar (Fire)
open ProxyCalendar.ObservedForest (barrier Nonnegative)

variable {n m c b r : Nat}

/-- Physical scalar production uses the direct or terminal donor in the
actual snapshot, including the independent launch slot of a clone. -/
theorem scalar {edges : Edges n m} {cache : Table n b} {factor : ℝ≥0}
    {placement : Placement n c} {permits : Registered edges c → Bool}
    {row : Registered edges c} {sample : Fire × Body (Copy n c)} {price : ℝ≥0}
    {book : Book (Copy n c) (Copy n c)}
    (callback : Callback placement row sample price)
    (registered : row ∈ NativeCopiedRows.register (NativeRoles.operations edges cache factor) placement permits)
    {real : row.op.head.role.real = true} (effect : row.op.effect = .scalar real)
    (honors : RegisteredReceivers.Honors (NativeCopiedRows.compiled cache factor placement permits) book)
    (sampled : sample ∈ book.samples) :
    RegisteredReceivers.Archived book sample.1 (NativeCopiedRows.fire cache placement row.head)
      ((price : ℝ) + (edges.get row.op.id).weight + (NativeRoles.phase cache row.op.head).offset) := by
  let batch := fun donor : PhysicalBusiness.Donor =>
    (⟨row.tail,donor,[row.business cache placement]⟩ : PhysicalBusiness.Batch (OriginalRows.graph edges) Copy.site)
  have emitted : ∃ donor, row.batch cache placement = some (batch donor) ∧
      BodyAssembly.SnapshotDonor (batch donor) sample price := by
    cases callback with
    | direct a dispatch live fired read =>
      exact ⟨.direct sample.1.address, by simp [Registered.batch,dispatch,live,fired,batch], .inl ⟨rfl,read⟩⟩
    | terminal a dispatch live fired read =>
      exact ⟨.terminal sample.1.address, by simp [Registered.batch,dispatch,live,fired,batch], .inr ⟨rfl,read⟩⟩
  obtain ⟨donor,built,read⟩ := emitted
  apply honors sample sampled (batch donor) (NativeCopiedRows.compiled_emit _ _ _ _ registered built)
    price read.fixed (row.business cache placement) (List.mem_singleton_self _) _ _
  simp [RegisteredReceivers.intended,Registered.business,effect]

variable {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {params : Parameters}

abbrev jobs (L : Layout q params c r) := L.jobs.map IndexedRootForest.Job.original

abbrev native (L : Layout q params c r) :=
  NativeRootForest.run (compiled L) L.seeds (jobs L) (GraphForest.initial L.source)

def Ordered (L : Layout q params c r) : Prop := (jobs L).Pairwise (fun a b => a.id < b.id)

def Covers (L : Layout q params c r) (a : Copy q.addresses.size c) : Prop :=
  ∃ job ∈ jobs L, job.id = L.placement.root a ∧ job.handles.Owns a ∧
    ∀ book, job.Covers (compiled L) book

/-- The ordinary positive-width grid covers a copied handle for every
incoming book. Coverage therefore uses static geometry and ownership. -/
theorem covers_grid (L : Layout q params c r) (a : Copy q.addresses.size c)
    (job : Job (Copy q.addresses.size c) (Copy q.addresses.size c))
    (positive : CompleteNativeGrid.PositiveWidths job.tree)
    (present : CompleteNativeGrid.uniformJob job positive ∈ jobs L)
    (home : job.id = L.placement.root a) (owned : job.handles.Owns a)
    (inverse : ∀ site x, job.location.handle site = some x → job.location.address x = site)
    (installed : ∀ x, job.handles.Owns x → NativeCalendarCoverage.Installed job.location x) : Covers L a :=
  ⟨_,present,home,owned,fun book => CompleteNativeGrid.uniform_job_covers job positive (compiled L) book inverse installed⟩

structure Seen (L : Layout q params c r) (a : Copy q.addresses.size c) where
  root : Executed (Copy q.addresses.size c) (Copy q.addresses.size c)
  opened : root ∈ (native L).opened
  sample : Sample (Copy q.addresses.size c) (Copy q.addresses.size c) root.job.tree
  archived : sample ∈ root.samples
  logged : Logged root.job.location (compiled L) sample (native L).book
  handle : sample.handle = a
  home : root.job.id = L.placement.root a

abbrev Seen.record {L : Layout q params c r} {a : Copy q.addresses.size c} (o : Seen L a) :=
  (o.sample.reading.event,o.sample.snapshot)

theorem Seen.sampled (compare : DecidableLE ℝ) {L : Layout q params c r} {a : Copy q.addresses.size c}
    (o : Seen L a) : o.record ∈ (finalBook compare L).samples := by
  rw [NativeCopiedReceipts.finalBook_eq]
  exact o.logged.sample

theorem Seen.address {L : Layout q params c r} {a : Copy q.addresses.size c} (o : Seen L a) :
    o.record.1.address = a.index.val := by
  have member := (NativeRootForest.entered (compiled L) L.seeds (jobs L) (GraphForest.initial L.source) o.root o.opened).1
  obtain ⟨j,mem,eq⟩ := List.mem_map.mp member
  have templates := L.templates j mem
  rw [eq] at templates
  change o.sample.reading.event.address = _
  rw [o.logged.template]
  change (o.root.job.location.ports.template o.sample.handle).address = _
  rw [templates,o.handle]
  rfl

theorem Seen.root_id {L : Layout q params c r} {a : Copy q.addresses.size c} (o : Seen L a) :
    o.record.1.root = L.placement.root a := by
  change o.sample.reading.event.root = _
  rw [o.logged.template]
  exact o.home

/-- Activation instantiates the stored coverage proof on the incoming
book of the particular opened root. The resulting sample belongs to the
global physical history. -/
theorem seen (L : Layout q params c r) (ordered : Ordered L) (a : Copy q.addresses.size c)
    (cover : Covers L a)
    (enabled : GraphForest.rootEnabled L.seeds (native L).book (L.placement.root a) = true) :
    Nonempty (Seen L a) := by
  obtain ⟨job,member,home,owned,complete⟩ := cover
  obtain ⟨opened,occurs,same⟩ := NativeRootForest.activated (compiled L) L.seeds (jobs L) ordered
    (GraphForest.initial L.source) job member (home ▸ enabled)
  have origin := NativeRootForest.entered (compiled L) L.seeds (jobs L) (GraphForest.initial L.source) opened occurs
  have sound := (NativeRootForest.run_sound (compiled L) L.seeds (jobs L) (GraphForest.initial L.source)
    (PhysicalBusiness.initial_sound _ _ _ L.source rfl)).2 opened occurs |>.1
  subst job
  let actual := opened.job.run (compiled L) opened.before
  have actualMem : actual ∈ (native L).opened := by
    change opened.job.run (compiled L) opened.before ∈ _
    rwa [← origin.2.1]
  obtain ⟨o,mem,handle⟩ := complete opened.before a owned
  have initial := NativePhysicalCalendar.initial_valid opened.job.location (compiled L) opened.before
    (opened.job.quote opened.before) (opened.job.opening opened.before) q.source sound
  have spec := NativePhysicalCalendar.run_spec opened.job.location (compiled L) (opened.job.layout opened.before)
    (opened.job.opening opened.before) (opened.job.cap opened.before) (opened.job.window_bounds opened.before)
    (opened.job.initial opened.before) q.source initial
  have localLog := spec.1.2 o mem
  have ext : GraphActivation.Extension actual.after (native L).book := by
    change GraphActivation.Extension (opened.job.run (compiled L) opened.before).after _
    rw [← origin.2.1]
    exact origin.2.2.2
  exact ⟨⟨actual,actualMem,o,mem,⟨localLog.assigned,ext.event _ localLog.event,ext.sample _ localLog.sample,
    localLog.template,localLog.passive⟩,handle,home⟩⟩

theorem Seen.enabled {L : Layout q params c r} {a : Copy q.addresses.size c} (o : Seen L a) :
    GraphForest.rootEnabled L.seeds (native L).book (L.placement.root a) = true := by
  have origin := NativeRootForest.entered (compiled L) L.seeds (jobs L) (GraphForest.initial L.source) o.root o.opened
  apply (GraphActivation.enabled_iff ..).mpr
  rw [← o.home]
  rcases origin.2.2.1 with seed | ⟨offer,mem,target,before⟩
  · exact .inl seed
  · have ext : GraphActivation.Extension (o.root.job.run (compiled L) o.root.before).after (native L).book :=
      origin.2.1 ▸ origin.2.2.2
    exact .inr ⟨offer,ext.offer _ ((o.root.job.origin (compiled L) o.root.before).1.offer _ mem),target,before⟩

private theorem honors (L : Layout q params c r) : RegisteredReceivers.Honors (compiled L) (native L).book :=
  NativeRootReceipts.preserves (compiled L) (RegisteredReceivers.Honors (compiled L)) L.seeds (jobs L)
    (fun job _ => RegisteredReceivers.commit job.location.ports (compiled L)) (GraphForest.initial L.source)
    (fun _ h => by contradiction)

/-- A registered scalar observed at a physical donor activates an
arbitrary covered later root. A recipient in the donor's own root inherits
the already-open job. -/
theorem receiver (L : Layout q params c r) (ordered : Ordered L) {a : Copy q.addresses.size c}
    (o : Seen L a) (row : Registered (HardeningPipeline.edges q.numerical) c) {p : ℝ≥0}
    (donor : Callback L.placement row o.record p)
    (registered : row ∈ NativeCopiedRows.register (NativeRoles.operations _
      (NativeRoles.table (geometry q params)) params.guard) L.placement L.permits)
    {real : row.op.head.role.real = true} (effect : row.op.effect = .scalar real)
    (order : L.placement.root a ≤ L.placement.root row.head) (cover : Covers L row.head) :
    Nonempty (Seen L row.head) := by
  apply seen L ordered _ cover
  rcases lt_or_eq_of_le order with forward | same
  · obtain ⟨frontier,offer⟩ := scalar donor registered effect (honors L) o.logged.sample
    apply (GraphActivation.enabled_iff ..).mpr
    refine .inr ⟨_,offer,rfl,?_⟩
    change o.record.1.root < L.placement.root row.head
    rwa [o.root_id]
  · exact same ▸ o.enabled

theorem Seen.cross_serial {L : Layout q params c r} (ordered : Ordered L) {a b : Copy q.addresses.size c}
    (x : Seen L a) (y : Seen L b) (order : L.placement.root a < L.placement.root b) :
    x.record.1.serial < y.record.1.serial := by
  have fires {u : Copy q.addresses.size c} (v : Seen L u) : v.record.1 ∈ v.root.fires :=
    List.mem_map.mpr ⟨v.sample.reading,NativeEntryRelease.reading_archived (compiled L) L.seeds (jobs L)
      (GraphForest.initial L.source) v.root v.opened v.sample v.archived,rfl⟩
  apply NativeRootReceipts.cross_serial (compiled L) L.seeds (jobs L) ordered (GraphForest.initial L.source)
    x.opened y.opened _ (fires x) (fires y)
  rwa [x.home,y.home]

/-- A payment can cross a root in strictly increasing order, or pay the
actual same-job backward LCA unit. The equal-root branch uses one typed
execution and can compare the two retained native addresses. -/
inductive Paid {L : Layout q params c r} {a b : Copy q.addresses.size c} (x : Seen L a) (y : Seen L b) : Prop where
  | forward (order : L.placement.root a < L.placement.root b)
  | same (eq : y.root = x.root) (nonnegative : Nonnegative x.root.job.tree)
      (gap : x.record.1.key + barrier x.sample.reading.address
        ((eq ▸ y.sample : Sample _ _ x.root.job.tree).reading.address) < y.record.1.key)

theorem Seen.shared {L : Layout q params c r} (ordered : Ordered L) {a b : Copy q.addresses.size c}
    (x : Seen L a) (y : Seen L b) (same : L.placement.root a = L.placement.root b) : y.root = x.root :=
  NativeJobChronology.opened_unique (compiled L) L.seeds (jobs L) ordered (GraphForest.initial L.source)
    y.opened x.opened (y.home.trans (same.symm.trans x.home.symm))

theorem Paid.serial {L : Layout q params c r} (ordered : Ordered L) {a b : Copy q.addresses.size c}
    {x : Seen L a} {y : Seen L b} (payment : Paid x y) : x.record.1.serial < y.record.1.serial := by
  cases payment with
  | forward order => exact x.cross_serial ordered y order
  | same eq nonnegative gap =>
    let other : Sample _ _ x.root.job.tree := eq ▸ y.sample
    have transfer {u v : Executed (Copy q.addresses.size c) (Copy q.addresses.size c)} (same : u = v)
        (o : Sample _ _ u.job.tree) (mem : o ∈ u.samples) :
        (same ▸ o : Sample _ _ v.job.tree) ∈ v.samples ∧
        (same ▸ o : Sample _ _ v.job.tree).reading.event = o.reading.event := by
      subst v
      exact ⟨mem,rfl⟩
    obtain ⟨inRoot,event⟩ := transfer eq y.sample y.archived
    have strict : x.record.1.key + barrier x.sample.reading.address other.reading.address < other.reading.event.key := by
      rw [show other.reading.event = y.sample.reading.event from event]
      exact gap
    have earlier := NativeJobChronology.earlier_of_barrier (compiled L) L.seeds (jobs L) (GraphForest.initial L.source)
      x.root x.opened nonnegative x.archived inRoot strict
    simpa only [event] using earlier

/-- The observation following a paid, tight write obtains precisely the
price of that full copy in its own snapshot. No serial-order hypothesis
or exact-receipt hypothesis is required. -/
theorem read (compare : DecidableLE ℝ) (L : Layout q params c r) (ordered : Ordered L)
    {label : Fin q.addresses.size → ℝ≥0} (feasible : Potential (HardeningPipeline.edges q.numerical) q.source label)
    {a b : Copy q.addresses.size c} (x : Seen L a) (y : Seen L b)
    (row : Registered (HardeningPipeline.edges q.numerical) c) {p : ℝ≥0}
    (donor : Callback L.placement row x.record p)
    (registered : row ∈ NativeCopiedRows.register (NativeRoles.operations _
      (NativeRoles.table (geometry q params)) params.guard) L.placement L.permits)
    {lane : Order} (effect : row.op.effect = .write lane)
    (tight : p + ((HardeningPipeline.edges q.numerical).get row.op.id).weight = label row.head.site)
    (paid : Paid x y) : ExteriorWrites.slot y.record.2 lane row.head = some (label row.head.site) := by
  apply NativeCopiedReceipts.read_after compare L feasible (x.sampled compare) (y.sampled compare) (paid.serial ordered)
  exact tight ▸ donor.written registered effect

end UndirectedSSSP.NativeCopiedAdmission
