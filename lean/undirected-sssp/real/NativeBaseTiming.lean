import NativeBasePropagation
import NativeActivePropagation

/-! The LCA unit in the actual native job is bounded by the merge-link
height at every generated incidence. Real callback keys can be compared
at their recorded leaves, with the original labels used only in proofs. -/

noncomputable section
namespace UndirectedSSSP.NativeBaseTiming

open scoped NNReal
open NativeGroupedSolve (Parameters geometry)
open ExecutableFrontend (InputEdges SourceMask)
open NativeCopiedRows (Copy Registered)
open NativeBaseJobs (placed F)
open NativeCopiedBoundary (cache edges label)
open NativeCopiedReceipts (compiled)
open NativeCopiedAdmission (Seen)
open NativeOldRegistration (Demand base)
open NativeRootForest (Executed Job)
open NativePhysicalCalendar (Sample)
open ProxyCalendar.ObservedForest (barrier Nonnegative)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {params : Parameters} {ε : ℝ} {ep : 0 < ε}

abbrev layout (q : mask.Quotient) (params : Parameters) (ε : ℝ) (ep : 0 < ε) :=
  NativeBaseJobs.layout q params ε (NativeBaseJobs.widths _ _ _ ep)

theorem root_member {a : Copy q.addresses.size 1} (x : Seen (layout q params ε ep) a) :
    x.root.job ∈ NativeCopiedAdmission.jobs (layout q params ε ep) :=
  (NativeRootForest.entered (compiled _) _ _ (GraphForest.initial _) x.root x.opened).1

private theorem template {job : Job (Copy q.addresses.size 1) (Copy q.addresses.size 1)}
    (member : job ∈ NativeCopiedAdmission.jobs (layout q params ε ep)) :
    NativeCopiedForest.Templates (cache q params) (placed q params ε) job.location.ports := by
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp member
  exact (layout q params ε ep).templates j mem

private theorem injective {job : Job (Copy q.addresses.size 1) (Copy q.addresses.size 1)}
    (member : job ∈ NativeCopiedAdmission.jobs (layout q params ε ep)) :
    Function.Injective (fun a => (job.location.ports.template a).address) := by
  intro x y equal
  change (job.location.ports.template x).address = (job.location.ports.template y).address at equal
  rw [template member x,template member y] at equal
  exact Copy.index_injective (Fin.ext equal)

private theorem registration {job : Job (Copy q.addresses.size 1) (Copy q.addresses.size 1)}
    (member : job ∈ NativeCopiedAdmission.jobs (layout q params ε ep)) :
    NativePrices.Registered job.location.ports (compiled (layout q params ε ep)) := by
  intro batch present row inside y target _
  obtain ⟨a,rfl⟩ := NativeCopiedRows.targets_actual _ _ _ _ batch present row inside y target
  change (job.location.ports.template (job.location.ports.destination
    (NativeCopiedRows.fire (NativeBaseJobs.cache q params) (placed q params ε) a))).address = a.index.val
  rw [NativeBaseJobs.job_destination _ _ _ _ member a,template member a]
  rfl

private theorem nn {t : MarkTree.Tree ℝ} (positive : CompleteNativeGrid.PositiveWidths t) : Nonnegative t := by
  induction t with
  | vertex => trivial
  | join l w r il ir => exact ⟨positive.1.le,il positive.2.1,ir positive.2.2⟩

theorem tree_nonnegative {a : Copy q.addresses.size 1} (x : Seen (layout q params ε ep) a) :
    Nonnegative x.root.job.tree := nn (NativeBaseJobs.job_widths _ _ _ _ (root_member x))

def inRoot {a : Copy q.addresses.size 1} (x : Seen (layout q params ε ep) a)
    (r : Executed (Copy q.addresses.size 1) (Copy q.addresses.size 1)) (same : x.root = r) :
    Sample (Copy q.addresses.size 1) (Copy q.addresses.size 1) r.job.tree := same ▸ x.sample

theorem inRoot_mem {a : Copy q.addresses.size 1} (x : Seen (layout q params ε ep) a)
    (r : Executed (Copy q.addresses.size 1) (Copy q.addresses.size 1)) (same : x.root = r) :
    inRoot x r same ∈ r.samples := by cases same; exact x.archived

theorem inRoot_event {a : Copy q.addresses.size 1} (x : Seen (layout q params ε ep) a)
    (r : Executed (Copy q.addresses.size 1) (Copy q.addresses.size 1)) (same : x.root = r) :
    (inRoot x r same).reading.event = x.record.1 := by cases same; rfl

theorem assigned {a : Copy q.addresses.size 1} (x : Seen (layout q params ε ep) a)
    (r : Executed (Copy q.addresses.size 1) (Copy q.addresses.size 1)) (same : x.root = r) :
    r.job.location.handle (inRoot x r same).reading.address = some a := by
  cases same
  exact x.logged.assigned.trans (congrArg some x.handle)

/-- The fee is paid between the actual rooted job pointers, including
passive ticket endpoints with no real observation at that address. -/
theorem pointer_barrier {job : Job (Copy q.addresses.size 1) (Copy q.addresses.size 1)}
    (member : job ∈ NativeCopiedAdmission.jobs (layout q params ε ep))
    (d : Demand (edges q)) (gen : d.Generated params.guard (cache q params))
    (a b : Copy q.addresses.size 1) (tail : base a.role = d.tail) (head : base b.role = d.head)
    (first : (placed q params ε).root a = job.id) (second : (placed q params ε).root b = job.id) :
    barrier (job.location.address a) (job.location.address b) ≤
      (NativeBaseForest.link (geometry q params) ε params.guard d).height := by
  let g := geometry q params
  let link := NativeBaseForest.link g ε params.guard d
  let links := (NativeBaseForest.order g ε params.guard).1
  have listed : link ∈ links := (NativeBaseForest.order_perm g ε params.guard).mem_iff.2
    (List.mem_map.mpr ⟨d,(NativeBaseForest.demands_exact g params.guard d).mpr gen,rfl⟩)
  have arc : NativeMergeHierarchy.Arc links (· ≤ link.height) d.tail.index d.head.index :=
    ⟨link,listed,le_rfl,.inl ⟨rfl,rfl⟩⟩
  have old := NativeBaseCuts.paid links (NativeBaseForest.ordered g ε params.guard) (.cons arc (.nil _))
  have test := NativeBaseJobs.clock_test q params ε _ member a b first second link.height
  rw [tail,head] at test
  exact (NativeOldRegistration.localTest_barrier (NativeBaseWidths.link_positive g
    (NativeGroupedSolve.positive q) ε ep params.guard d gen).le _ _).mp (test.trans old)

/-- The exact native callback positions pay the merge height of the
particular numbered link, including receipt/sentinel base aliases. -/
theorem admitted_barrier (d : Demand (edges q)) (gen : d.Generated params.guard (cache q params))
    {a b : Copy q.addresses.size 1} (x : Seen (layout q params ε ep) a) (y : Seen (layout q params ε ep) b)
    (tail : base a.role = d.tail) (head : base b.role = d.head) (same : y.root = x.root) :
    barrier x.sample.reading.address (inRoot y x.root same).reading.address ≤
      (NativeBaseForest.link (geometry q params) ε params.guard d).height := by
  have second := y.home.symm.trans (congrArg (fun r => r.job.id) same)
  have charged := pointer_barrier (root_member x) d gen a b tail head x.home.symm second
  have firstAt := NativeBaseJobs.address_inverse _ _ _ _ (root_member x) _ a (assigned x x.root rfl)
  have secondAt := NativeBaseJobs.address_inverse _ _ _ _ (root_member x) _ b (assigned y x.root same)
  rw [← secondAt]
  change barrier (inRoot x x.root rfl).reading.address (x.root.job.location.address b) ≤ _
  rw [← firstAt]
  exact charged

private theorem le_force (address : Nat) (z : ℝ) (offers : List ProxyCalendar.Offer) :
    ScalarExecution.current address z offers ≤ z := by
  induction offers with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [ScalarExecution.current]
    split <;> first | exact (min_le_right _ _).trans ih | exact ih

theorem force_bound {a : Copy q.addresses.size 1} (x : Seen (layout q params ε ep) a) :
    x.record.1.key ≤ NativeCopiedCalibration.roleForce q params a := by
  let L := layout q params ε ep
  have reading := NativeEntryRelease.reading_archived (compiled L) L.seeds (NativeCopiedAdmission.jobs L)
    (GraphForest.initial L.source) x.root x.opened x.sample x.archived
  have event : x.record.1 ∈ (x.root.job.run (compiled L) x.root.before).fires := by
    change x.record.1 ∈ (x.root.job.run (compiled L) x.root.before).result.2.map NativeSchedule.Reading.event
    rw [← NativeEntryRelease.executed_result (compiled L) L.seeds (NativeCopiedAdmission.jobs L)
      (GraphForest.initial L.source) x.root x.opened]
    exact List.mem_map.mpr ⟨_,reading,rfl⟩
  have addr : x.record.1.address = (x.root.job.location.ports.template a).address := by
    rw [template (root_member x) a]
    exact x.address
  have before := NativeHostWake.callback_upper (compiled L) x.root.job x.root.before event a addr (injective (root_member x))
  have upper := before.trans (le_force _ _ _)
  rwa [NativeBaseJobs.job_force _ _ _ _ (root_member x)] at upper

theorem source_key (x : Seen (layout q params ε ep) (NativeBaseJobs.rootCopy q)) : x.record.1.key ≤ 0 := by
  have h := force_bound x
  change x.record.1.key ≤ ((NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q params)).get q.source : ℝ) at h
  rwa [NativeCopiedCalibration.upper_source,NNReal.coe_zero] at h

/-- A literal offer retains the writer's cut at the selected recipient.
The definition covers original scalar rows and source-free host hooks. -/
def literal {a : Copy q.addresses.size 1} (x : Seen (layout q params ε ep) a)
    (b : Copy q.addresses.size 1) (p : ℝ) : ProxyCalendar.Offer :=
  let target := NativeCopiedRows.fire (cache q params) (placed q params ε) b
  ProxyCalendar.emit x.record.1 target p (fun _ =>
    x.sample.reading.cut (x.root.job.location.address (x.root.job.location.ports.destination target)))

theorem offer_deadline {a b : Copy q.addresses.size 1} (x : Seen (layout q params ε ep) a)
    (y : Seen (layout q params ε ep) b) (same : y.root = x.root) (distinct : a ≠ b)
    (price limit : ℝ) (paid : x.record.1.key + barrier x.sample.reading.address
      (inRoot y x.root same).reading.address ≤ limit) (bound : price ≤ limit)
    (stored : literal x b price ∈ x.root.after.offers) : y.record.1.key ≤ limit := by
  let L := layout q params ε ep
  let r := x.root
  let sampled := inRoot y r same
  let target := NativeCopiedRows.fire (cache q params) (placed q params ε) b
  change ProxyCalendar.emit x.record.1 target price (fun _ => x.sample.reading.cut
    (r.job.location.address (r.job.location.ports.destination target))) ∈ r.after.offers at stored
  have inverse := NativeBaseJobs.address_inverse _ _ _ _ (root_member x) _ b (assigned y r same)
  have loc : r.job.location.ports.destination target = b :=
    NativeBaseJobs.job_destination _ _ _ _ (root_member x) b
  have saved : ProxyCalendar.emit x.record.1 target price (fun _ => x.sample.reading.cut sampled.reading.address) ∈ r.after.offers := by
    rw [loc,inverse] at stored
    exact stored
  have different : x.sample.reading.address ≠ sampled.reading.address := by
    intro equal
    have first := assigned x r rfl
    change r.job.location.handle x.sample.reading.address = some a at first
    rw [equal,assigned y r same] at first
    exact distinct (Option.some.inj first).symm
  have home : target.root = r.job.id := by
    change (placed q params ε).root b = r.job.id
    exact y.home.symm.trans (congrArg (fun e => e.job.id) same)
  have addr : target.address = sampled.reading.event.address := by
    change b.index.val = (inRoot y r same).reading.event.address
    rw [inRoot_event,y.address]
  let env := GraphForest.initial (A := Copy q.addresses.size 1) L.source
  have first := NativeEntryRelease.reading_archived (compiled L) L.seeds (NativeCopiedAdmission.jobs L)
    env r x.opened x.sample x.archived
  have second := NativeEntryRelease.reading_archived (compiled L) L.seeds (NativeCopiedAdmission.jobs L)
    env r x.opened sampled (inRoot_mem y r same)
  have actual := NativeEntryRelease.executed_result (compiled L) L.seeds (NativeCopiedAdmission.jobs L) env r x.opened
  change x.sample.reading ∈ r.result.2 at first
  change sampled.reading ∈ r.result.2 at second
  change _ ∈ r.result.1.book.offers at saved
  rw [actual] at first second saved
  have due := NativeChronology.proxy_deadline (compiled L) r.job r.before (registration (root_member x))
    (injective (root_member x)) (nn (NativeBaseJobs.job_widths _ _ _ _ (root_member x)))
    first first second le_rfl different target home addr price limit paid bound saved
  change (inRoot y r same).reading.event.key ≤ limit at due
  rwa [inRoot_event] at due

/-- An installed copied edge is delivered at the target's actual cut.
The same bound covers both relative serial orders of the observed jobs. -/
theorem scalar_deadline {a b : Copy q.addresses.size 1} (x : Seen (layout q params ε ep) a)
    (y : Seen (layout q params ε ep) b) (same : y.root = x.root) (distinct : a ≠ b)
    (row : Registered (edges q) 1) (head : row.head = b) {p : ℝ≥0}
    (donor : NativeCopiedReceipts.Callback (placed q params ε) row x.record p)
    (installed : row ∈ NativeCopiedRows.register (NativeRoles.operations (edges q) (cache q params) params.guard)
      (placed q params ε) (layout q params ε ep).permits)
    {live : row.op.head.role.real = true} (effect : row.op.effect = .scalar live) (limit : ℝ)
    (paid : x.record.1.key + barrier x.sample.reading.address (inRoot y x.root same).reading.address ≤ limit)
    (bound : (p : ℝ) + ((edges q).get row.op.id).weight + (NativeRoles.phase (cache q params) row.op.head).offset ≤ limit) :
    y.record.1.key ≤ limit := by
  let L := layout q params ε ep
  let r := x.root
  let target := NativeCopiedRows.fire (cache q params) (placed q params ε) row.head
  let price : ℝ := (p : ℝ) + ((edges q).get row.op.id).weight + (NativeRoles.phase (cache q params) row.op.head).offset
  let batch := fun source : PhysicalBusiness.Donor =>
    (⟨row.tail,source,[row.business (cache q params) (placed q params ε)]⟩ :
      PhysicalBusiness.Batch (OriginalRows.graph (edges q)) Copy.site)
  have emitted : ∃ source, row.batch (cache q params) (placed q params ε) = some (batch source) ∧
      BodyAssembly.SnapshotDonor (batch source) x.record p := by
    cases donor with
    | direct a dispatch owned fired read =>
      exact ⟨.direct x.record.1.address,by simp [Registered.batch,dispatch,owned,fired,batch],.inl ⟨rfl,read⟩⟩
    | terminal a dispatch owned fired read =>
      exact ⟨.terminal x.record.1.address,by simp [Registered.batch,dispatch,owned,fired,batch],.inr ⟨rfl,read⟩⟩
  obtain ⟨source,build,bank⟩ := emitted
  have stored := NativeActivePropagation.written_at_cut (compiled L) L.seeds (NativeCopiedAdmission.jobs L)
    (GraphForest.initial L.source) r x.opened x.sample x.archived (batch source)
    (NativeCopiedRows.compiled_emit _ _ _ _ installed build) p bank.fixed
    (row.business (cache q params) (placed q params ε)) (List.mem_singleton_self _) target price
    (by simp [RegisteredReceivers.intended,Registered.business,effect,target,price])
  have original : literal x row.head price ∈ r.after.offers := stored
  rw [head] at original
  exact offer_deadline x y same distinct price limit paid bound original

end UndirectedSSSP.NativeBaseTiming
