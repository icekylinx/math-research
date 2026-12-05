import NativeSoftBodyRetainedPrefix
import NativeSoftBodyCarryGrid
import NativeSoftBodyWarmChronology
import NativeSoftBodyRootTapes
import NativeSoftBodySlotPreparation
import NativeQuotedForestAgenda
import NativeQuotedRootCalendar
import NativeSoftBodyHandleOffsets
import NativeSoftBodyRefinement

/-! The forest using each root’s supplied itinerary quote executes the sparse, stable handled-heap
closure at its real callbacks. Root changes preserve the finite raw store
and both generations of deferred tickets. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeRetainedQuotedAgenda
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open NativeQuotedForestAgenda (Prepared jobs spec jobs_exact)
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeQuotedForestEntries (Entry)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
open NativeSoftBodyMemory (owner bank)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
variable (routing : NativeQuotedRouting.Family q p D δ ε slot)
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "R" => NativeCopiedReceipts.compiled (L)
local notation "registrations" => NativeCopiedRows.register (NativeRoles.operations (HardeningPipeline.edges q.numerical) (T) p.guard) (L).placement (L).permits
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "E" => Entry q p D δ ε slot routing
local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement
local notation "extent" => 8*q.addresses.size*(2*capacity q D)
local notation "force_" => fun (a : H) => NativeCalibratedWindows.roleForce (geometry q p) (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) a.role

local notation "addr" => NativeCopiedForest.addressing (L).source
local notation "own" => fun i => owner (T) ((addr).decode i)
local notation "degree" => fun t => ((R).internal t).length
local notation "agrees" => fun carry book => NativeSoftBodyFrontierTransaction.Valid (addr) (own) (roots).get (degree) book carry

structure Ready where
  job : J
  listed : job∈(L).jobs
  force : H→ℝ
  force_eq : force=(force_)
  writer : IndexedNativeCalendar.Dispatch job.original.location.ports (R) (extent) (R).batches.length

private def schedule : NativeCappedRootAgenda.Spec H H (Ready q p D δ ε slot) J E D.count :=
  ⟨(·.job),(·.root),(·.job),(·.before),(·.after),fun book => PhysicalBusiness.Sound G q.source Copy.site book.physical ∧ DirectReceipts.History (R) book⟩

private def packedJobs (words : Vector (List (NativeSoftBodySlotTape.Word H)) D.count)
    (built : words=NativeSoftBodySlotTape.bank q p D δ ε) :
    List (Ready q p D δ ε slot) :=
  let shared := NativeCopiedForest.prepare (L).source (T) (L).placement (R)
  let geom := geometry q p
  let upper := NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)
  let force := fun (a : H) => NativeCalibratedWindows.roleForce geom upper a.role
  let js := NativeSoftBodyRootTapes.jobs q p D δ ε slot words built
  js.attach.map fun (j : {job : J // job∈js}) =>
    have listed : j.val∈(L).jobs := NativeSoftBodyRootTapes.listed q p D δ ε slot words built ▸ j.property
    ⟨j.1,listed,force,rfl,NativeCopiedForest.writer shared j.1.original.location.ports ((L).templates j.1 listed)⟩

private theorem packed_jobs (words : Vector (List (NativeSoftBodySlotTape.Word H)) D.count)
    (built : words=NativeSoftBodySlotTape.bank q p D δ ε) :
    (packedJobs q p D δ ε slot words built).map (·.job)=(L).jobs := by
  unfold packedJobs
  simp only [List.map_map]
  exact (List.attach_map_subtype_val _).trans (NativeSoftBodyRootTapes.listed q p D δ ε slot words built)

private theorem booked {xs start receipts last} (traced : NativeCappedRootAgenda.Trace
    (schedule q p D δ ε slot routing) (L).seeds xs start receipts last) :
    NativeCappedRootAgenda.Trace (spec q p D δ ε slot routing) (L).seeds xs start receipts last := by
  induction traced with
  | nil => exact .nil _
  | skip j cold _ ih => exact .skip j cold ih
  | step e _ ih => exact .step e ih

/-- A physical root archive and all of its retimed sample readings share
the same original packet origins. The generic itinerary may be specialized
to any normalized clock assignment. -/
def HeaderGrid (e : E) (archive : NativeSoftBodyWarmArchive.Archive) : Prop :=
  let quotes := routing e.job e.listed
  let code := NativeQuotedMemoryService.compile q p D δ ε slot quotes e.job e.listed
  let tree := NativeQuotedMemoryService.tree q p D δ ε slot quotes e.job e.listed
  let job := NativeQuotedRootCalendar.job q p D δ ε slot quotes e.job e.listed
  NativeSoftBodySpacedTree.Normal code.depth code.program none →
    ∃(physical : NativeColdGeometry.View H none tree) (lookup : Nat → Option NativeSoftBodyPacketAtlas.Row),
      (∃read reserve,NativeColdRegistration.Valid read reserve 0 0 physical) ∧
      NativeSoftBodyHeaderFields.Agrees lookup archive.last.2 ∧ NativeSoftBodyHeaderPresence.Covers lookup archive.last.2 ∧
      ∀x∈NativeSoftBodyWarmChronology.readings e,NativeSoftBodyObservedGrid.Seen lookup none 0 physical
        (job.opening e.before) (job.cap e.before) x.reading

def certifiedOpen (compare : DecidableLE ℝ) (index : NativeSoftBodyBusiness.Index (R) (owner (T))) (bankEq : index=bank q p D δ ε slot)
    (dir : NativeSoftBodyPositions.Directory (addr) index) (offsets : Vector (Option (Nat×Nat)) (extent))
    (packed : offsets=NativeSoftBodyHandleOffsets.bank q p D δ ε (NativeMemoryRegistration.micro q) (addr))
    (words : Vector (List (NativeSoftBodySlotTape.Word H)) D.count) (decoded : words=NativeSoftBodySlotTape.bank q p D δ ε) :
    ∀ pr book (idx : NativeArchiveIndex.Tables D.count (extent)) carry, IndexedRootForest.Valid (roots) book idx → (agrees) carry book →
      GraphForest.rootEnabled (L).seeds book ((schedule q p D δ ε slot routing).root ((schedule q p D δ ε slot routing).job pr)).val=true →
      (schedule q p D δ ε slot routing).valid book →
      {out : NativeCappedObserverAgenda.Entered (schedule q p D δ ε slot routing) (agrees) (roots) pr book //
        HeaderGrid q p D δ ε slot routing out.entry out.store.warm} := by
  intro pr book idx carry valid storage enabled good
  let j := pr.job
  let loc := NativeQuotedMemoryService.location q p D δ ε slot (routing j pr.listed) j pr.listed
  let τ := NativeQuotedMemoryService.tree q p D δ ε slot (routing j pr.listed) j pr.listed
  let family := NativeSoftBodyBusiness.atSite loc (R) index (owner (T))
  let refSlots := NativeColdMount.slots q p D δ ε slot j pr.listed
  let slots := NativeSoftBodySlotTape.slots q p D δ ε slot (addr) offsets words packed decoded j pr.listed
  have same : slots.names=refSlots.names := NativeSoftBodySlotTape.slot_names q p D δ ε slot (addr) offsets words packed decoded j pr.listed
  let machine := NativeSoftBodySlotPreparation.atJob q p D δ ε slot (routing j pr.listed) j pr.listed slots.names same
  let code := machine.val.code
  let which := fun x => (loc.handle x).bind (owner (T))
  let orders := fun x => dir.menu (which x)
  have correct (x : MarkTree.Site τ) : (orders x).entries.toList=(family x).tickets := dir.menu_entries (which x)
  have assigned (x : MarkTree.Site τ) : NativeSoftBodyFrontierTransaction.Scope (addr) (own) (orders x) (which x) :=
    dir.assigned (which x)
  have narrow (x : MarkTree.Site τ) (t : H) : ((orders x).positions t).length≤1 :=
    NativeSoftBodyFastRows.narrow (addr) index dir (NativeSoftBodyFastRows.physical (T) (L).placement) (which x) t
  have mono (t : H) : Monotone (loc.ports.adjust t) := by
    intro u v le
    change j.original.location.ports.adjust t u≤j.original.location.ports.adjust t v
    have listed : j∈(L).jobs := pr.listed
    obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
    obtain ⟨sites,live,equal⟩ := (NativeFiberJobs.shape ..).mp hit
    rw [equal]
    exact NativeCopiedRows.adjust_order _ _ t le
  have rooted (t : H) : (roots).get ((addr).slot t)≤loc.ports.ticketRoot t := by
    change (roots).get t.index≤j.original.location.ports.ticketRoot t
    rw [NativeCopiedForest.rootTable_read]
    have listed : j∈(L).jobs := pr.listed
    obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
    obtain ⟨sites,live,equal⟩ := (NativeFiberJobs.shape ..).mp hit
    rw [equal]
    exact le_rfl
  let page := fun x => (dir.page (which x)).val
  have fresh (x : MarkTree.Site τ) : NativeSoftBodyHeapClosure.Empty (orders x) (page x) := (dir.page (which x)).property
  let dispatch := fun x => NativeSoftBodyIndexedRoots.writer (rows:=(R)) (family:=family x) rfl pr.writer
  let vis := NativeSoftBodyCarryLeaf.visitor slots loc family
  let cached := {j.original with force:=fun _ => pr.force}
  let key := IndexedRootForest.quoted compare (roots) idx cached book
  let win := ArchiveRoot.extrema cached.handles key
  let start := NativeColdPhysical.mount slots (NativePhysicalCalendar.initial (tree:=τ) book key win.1)
  let out := NativeCappedKernel.begin slots code.leaders vis code.program win.1 ⟨win.2,true⟩ start
  let fit := NativeQuotedMemoryService.payment q p D δ ε slot (routing j pr.listed) j pr.listed
  let cuts := machine.val.source
  let ordinal (a : H) := NativeSoftBodyHandleOffsets.read offsets ((addr).slot a) j.root.val (fun _ => OrderedCuts.rank (j.original.location.address a))
  have ranked (a : H) : ordinal a=OrderedCuts.rank (loc.address a) := by
    rw [NativeQuotedMemoryService.ordinal]
    exact NativeSoftBodyHandleOffsets.read_job q p D δ ε slot (addr) offsets packed j pr.listed a _ rfl
  let table := machine.val.table
  let rendering := machine.val.view
  have regs : NativeSoftBodyFusedProgram.Matches table (NativeClockBlueprint.size τ) code.depth code.program rendering 0 0 :=
    machine.val.consistent
  let act := NativeSoftBodyCarryLeaf.fusedRoot (addr) (own) (roots).get (degree) slots loc family which orders correct (fun _ _ => rfl) page fresh assigned narrow mono rooted dispatch cuts ordinal ranked rendering
    (NativeQuotedRootCalendar.inverse q p D δ ε slot (routing j pr.listed) j pr.listed) table code regs win.1 ⟨win.2,true⟩ start
  let concrete := act.eval carry
  have step : concrete.1=out ∧ NativeSoftBodyFrontierTransaction.Valid (addr) (own) (roots).get (degree) out.1.store.machine.body concrete.2 :=
    act.correct carry storage trivial
  let state := NativeRetimeProjection.state fit concrete.1.1
  have changed : vis=NativeQuotedMemoryService.visitor q p D δ ε slot (routing j pr.listed) j pr.listed := by
    subst index
    exact NativeSoftBodySlotProgram.visitor slots refSlots same loc family
  let rad := NativePhysicalReserveTable.reserve (fun a b => (routing j pr.listed a b).leg) j.original.tree j.original.location.handle
  let task := NativeCappedMemoryForest.task q p D δ ε slot j pr.listed rad
  have prices : key=task.quote book := by
    rw [show key=cached.quote book from IndexedRootForest.quoted_exact compare (roots) idx cached book valid]
    change ArchiveRoot.key j.original.location.ports (fun _ => pr.force) book=_
    rw [pr.force_eq]
    rfl
  have result : state=NativeQuotedRootRecords.run q p D δ ε slot (routing j pr.listed) j pr.listed book := by
    dsimp only [state]
    rw [step.1]
    dsimp only [out,start,win]
    rw [changed,prices,show code=_ from machine.property,NativeSoftBodySlotProgram.mount slots refSlots same]
    unfold NativeCappedKernel.begin
    rw [NativeSoftBodySlotProgram.run slots refSlots same]
    rfl
  let e : E := ⟨j,pr.listed,book,state,result,j.named ▸ enabled,good.1,good.2⟩
  have bank : (agrees) concrete.2 (schedule q p D δ ε slot routing |>.after_ e) := by
    change NativeSoftBodyFrontierTransaction.Valid (addr) (own) (roots).get (degree) concrete.1.1.store.machine.body concrete.2
    rw [step.1];exact step.2
  refine ⟨⟨e,concrete.2,rfl,rfl,e.segment.1,bank,e.records.1.sound,e.effects.reads.1⟩,?_⟩
  intro normal
  have spacing : NativeSoftBodySpacedTree.Normal code.depth code.program none := by
    change NativeSoftBodySpacedTree.Normal machine.val.code.depth machine.val.code.program none
    rw [machine.property];exact normal
  obtain ⟨lookup,saved,covered,reads⟩ := NativeSoftBodyCarryGrid.archive (addr) (own) (roots).get (degree) slots loc family which orders correct (fun _ _ => rfl) page fresh assigned narrow mono rooted dispatch cuts ordinal ranked rendering
    (NativeQuotedRootCalendar.inverse q p D δ ε slot (routing j pr.listed) j pr.listed)
    table code regs spacing win.1 ⟨win.2,true⟩ start rfl carry storage
  refine ⟨rendering,lookup,machine.val.numbered,saved,covered,?_⟩
  have written : NativeSoftBodyWarmChronology.readings e=concrete.1.1.samples := by
    change (concrete.1.1.samples.map (NativeRetimeProjection.sample fit)).map (NativeSoftBodyWarmChronology.normalized fit)=_
    simp [List.map_map,Function.comp_def,NativeSoftBodyWarmChronology.undo]
  rw [written]
  intro x mem
  have seen := reads x mem
  dsimp only [win] at seen
  rw [prices] at seen
  exact seen

def openRoot (compare : DecidableLE ℝ) (index : NativeSoftBodyBusiness.Index (R) (owner (T))) (bankEq : index=bank q p D δ ε slot)
    (dir : NativeSoftBodyPositions.Directory (addr) index) (offsets : Vector (Option (Nat×Nat)) (extent))
    (packed : offsets=NativeSoftBodyHandleOffsets.bank q p D δ ε (NativeMemoryRegistration.micro q) (addr))
    (words : Vector (List (NativeSoftBodySlotTape.Word H)) D.count) (decoded : words=NativeSoftBodySlotTape.bank q p D δ ε) :
    NativeCappedObserverAgenda.Open (schedule q p D δ ε slot routing) (L).seeds (agrees) (roots) := by
  intro pr book idx carry valid storage enabled good
  exact (certifiedOpen q p D δ ε slot routing compare index bankEq dir offsets packed words decoded pr book idx carry valid storage enabled good).val

private def scopedRun (compare : DecidableLE ℝ) (select_ : List (Ready q p D δ ε slot) → List (Ready q p D δ ε slot)) :=
  let book := GraphForest.initial (A:=H) (L).source
  let stream := NativeSoftBodyHandleOffsets.stream q p D δ ε (NativeMemoryRegistration.micro q)
  let words := NativeSoftBodySlotTape.partition D.count (fun a : H => a.role.role.real) stream
  let prepared := packedJobs q p D δ ε slot words rfl
  let index := NativeArchiveIndex.empty D.count (extent)
  let bodies := bank q p D δ ε slot
  let dir := NativeSoftBodyPositions.prepare (addr) bodies
  let offsets := NativeMergePointers.scatter (stream.map (fun (a,w) => ((addr).slot a,w)))
  let start := NativeSoftBodyFrontierTransaction.start (b:=(geometry q p).bodyCount) (addr) book
  NativeSoftBodyRetainedAgenda.run (schedule q p D δ ε slot routing) (L).seeds (agrees) (roots) compare
    (openRoot q p D δ ε slot routing compare bodies rfl dir offsets rfl words rfl) (select_ prepared) book index start
    ⟨NativeArchiveIndex.empty_agrees _,fun _ no => by cases no⟩ (NativeSoftBodyFrontierTransaction.initial (addr) (own) (roots).get (degree) book (fun _ => rfl)) (fun _ no => by cases no)
    ⟨PhysicalBusiness.initial_sound _ _ _ (L).source rfl,(fun _ no => by cases no),(fun _ no => by cases no),(fun _ no => by cases no)⟩

/-- Last opened entry and its retained archive after an initial segment
of the actual prepared agenda. Disabled roots consume a guard check only. -/
def atPrefix (compare : DecidableLE ℝ) (limit : Nat) :=
  let out := scopedRun q p D δ ε slot routing compare (List.take limit)
  (out.opened.getLast?,out.carry.warm)

def run (compare : DecidableLE ℝ) :
    NativeSoftBodyRetainedAgenda.Outcome (spec q p D δ ε slot routing) (L).seeds (agrees) (L).jobs (GraphForest.initial (A:=H) (L).source) := by
  let out := scopedRun q p D δ ε slot routing compare id
  let words := NativeSoftBodySlotTape.bank q p D δ ε
  let prepared := packedJobs q p D δ ε slot words rfl
  have history := booked q p D δ ε slot routing out.trace
  have eq : prepared.map (schedule q p D δ ε slot routing).job=(L).jobs := packed_jobs q p D δ ε slot words rfl
  exact ⟨⟨out.book,out.opened,out.checks,out.serialChecks,out.writes,eq ▸ history,eq ▸ out.tested,
    out.examined,out.growth,out.final_valid⟩,out.carry,out.valid⟩

/-- The final retained archive belongs to the last opened root, including
when subsequent roots were disabled. -/
theorem last_grid (compare : DecidableLE ℝ) :
    let out := run q p D δ ε slot routing compare
    (out.opened=[] ∧ out.carry.warm.last=NativeSoftBodyWarmArchive.empty.last) ∨
      ∃e,out.opened.getLast?=some e ∧ HeaderGrid q p D δ ε slot routing e out.carry.warm := by
  let book := GraphForest.initial (A:=H) (L).source
  let stream := NativeSoftBodyHandleOffsets.stream q p D δ ε (NativeMemoryRegistration.micro q)
  let words := NativeSoftBodySlotTape.partition D.count (fun a : H => a.role.role.real) stream
  let prepared := packedJobs q p D δ ε slot words rfl
  let index := NativeArchiveIndex.empty D.count (extent)
  let bodies := bank q p D δ ε slot
  let dir := NativeSoftBodyPositions.prepare (addr) bodies
  let offsets := NativeMergePointers.scatter (stream.map (fun (a,w) => ((addr).slot a,w)))
  let start := NativeSoftBodyFrontierTransaction.start (b:=(geometry q p).bodyCount) (addr) book
  let go := openRoot q p D δ ε slot routing compare bodies rfl dir offsets rfl words rfl
  let relation (e : E) (c : NativeSoftBodyFrontierTransaction.Carry (extent) (geometry q p).bodyCount) :=
    HeaderGrid q p D δ ε slot routing e c.warm
  have reported := NativeSoftBodyRetainedLast.last (schedule q p D δ ε slot routing) (L).seeds (agrees) (roots) compare go relation
    (fun pr prior idx carry valid storage enabled good =>
      (certifiedOpen q p D δ ε slot routing compare bodies rfl dir offsets rfl words rfl pr prior idx carry valid storage enabled good).property)
    prepared book index start ⟨NativeArchiveIndex.empty_agrees _,fun _ no => by cases no⟩
    (NativeSoftBodyFrontierTransaction.initial (addr) (own) (roots).get (degree) book (fun _ => rfl)) (fun _ no => by cases no)
    ⟨PhysicalBusiness.initial_sound _ _ _ (L).source rfl,(fun _ no => by cases no),(fun _ no => by cases no),(fun _ no => by cases no)⟩
  rcases reported with ⟨cold,eq⟩|hit
  · exact .inl ⟨cold,congrArg (fun c => c.warm.last) eq⟩
  · exact .inr hit

/-- Relate each emitted entry to the actual header page retained when
its own execution prefix ended, including all preceding root updates. -/
theorem each_grid (compare : DecidableLE ℝ) (e : E) (seen : e∈(run q p D δ ε slot routing compare).opened) :
    ∃k,k≤(L).jobs.length ∧ (atPrefix q p D δ ε slot routing compare k).1=some e ∧
      HeaderGrid q p D δ ε slot routing e (atPrefix q p D δ ε slot routing compare k).2 := by
  let book := GraphForest.initial (A:=H) (L).source
  let stream := NativeSoftBodyHandleOffsets.stream q p D δ ε (NativeMemoryRegistration.micro q)
  let words := NativeSoftBodySlotTape.partition D.count (fun a : H => a.role.role.real) stream
  let prepared := packedJobs q p D δ ε slot words rfl
  let index := NativeArchiveIndex.empty D.count (extent)
  let bodies := bank q p D δ ε slot
  let dir := NativeSoftBodyPositions.prepare (addr) bodies
  let offsets := NativeMergePointers.scatter (stream.map (fun (a,w) => ((addr).slot a,w)))
  let start := NativeSoftBodyFrontierTransaction.start (b:=(geometry q p).bodyCount) (addr) book
  let go := openRoot q p D δ ε slot routing compare bodies rfl dir offsets rfl words rfl
  let relation (e : E) (c : NativeSoftBodyFrontierTransaction.Carry (extent) (geometry q p).bodyCount) :=
    HeaderGrid q p D δ ε slot routing e c.warm
  obtain ⟨front,tail,split_,end_,grid⟩ := NativeSoftBodyRetainedPrefix.archived (schedule q p D δ ε slot routing) (L).seeds (agrees) (roots) compare go relation
    (fun pr prior idx carry valid storage enabled good =>
      (certifiedOpen q p D δ ε slot routing compare bodies rfl dir offsets rfl words rfl pr prior idx carry valid storage enabled good).property)
    prepared book index start ⟨NativeArchiveIndex.empty_agrees _,fun _ no => by cases no⟩
    (NativeSoftBodyFrontierTransaction.initial (addr) (own) (roots).get (degree) book (fun _ => rfl)) (fun _ no => by cases no)
    ⟨PhysicalBusiness.initial_sound _ _ _ (L).source rfl,(fun _ no => by cases no),(fun _ no => by cases no),(fun _ no => by cases no)⟩ e seen
  have bound : front.length≤prepared.length := by rw [split_,List.length_append];omega
  have actual : prepared.length=(L).jobs.length := by
    rw [←packed_jobs q p D δ ε slot words rfl,List.length_map]
  have take : prepared.take front.length=front := by simp [split_]
  let walk (js : List (Ready q p D δ ε slot)) := NativeSoftBodyRetainedAgenda.run (schedule q p D δ ε slot routing)
    (L).seeds (agrees) (roots) compare go js book index start ⟨NativeArchiveIndex.empty_agrees _,fun _ no => by cases no⟩
    (NativeSoftBodyFrontierTransaction.initial (addr) (own) (roots).get (degree) book (fun _ => rfl)) (fun _ no => by cases no)
    ⟨PhysicalBusiness.initial_sound _ _ _ (L).source rfl,(fun _ no => by cases no),(fun _ no => by cases no),(fun _ no => by cases no)⟩
  refine ⟨front.length,bound.trans actual.le,?_,?_⟩
  · change (walk (prepared.take front.length)).opened.getLast?=some e
    rw [take];exact end_
  · change HeaderGrid q p D δ ε slot routing e (walk (prepared.take front.length)).carry.warm
    rw [take];exact grid

private theorem entries (x y : E) (job : x.job=y.job) (prior : x.before=y.before) : x=y := by
  cases x with
  | mk j reg before state ran active sound hist =>
    cases y with
    | mk k listed book rest loop hot ok story =>
      dsimp only at job prior
      subst k;subst book
      cases ran;cases loop;rfl

theorem actual (compare : DecidableLE ℝ) :
    let retained := run q p D δ ε slot routing compare
    let ref := NativeQuotedForestAgenda.run q p D δ ε slot routing compare
    retained.opened=ref.opened ∧ retained.book=ref.book ∧
      retained.carry.priorityWork≤retained.carry.priorityBudget ∧
      NativeSoftBodyPending.volume retained.carry.inbox+retained.carry.drained≤retained.carry.arrivals := by
  intro retained ref
  let S := spec q p D δ ε slot routing
  have active (e : E) : GraphForest.rootEnabled (L).seeds (S.before e) (S.root (S.declared e)).val=true :=
    e.job.named.symm ▸ e.active
  have eq := NativeSoftBodyRefinement.deterministic active (entries q p D δ ε slot routing) retained.trace ref.trace rfl rfl
  exact ⟨eq.1,eq.2,retained.valid.metered,retained.valid.base.2.2⟩

/-- A replay within the per-hook logarithmic allowance spends an actual
retirement. Larger generations retain their separate replay term. The
bounded prefix inspections are counted even when the whole cohort sleeps. -/
theorem priority_bound (compare : DecidableLE ℝ) :
    let state := (run q p D δ ε slot routing compare).carry
    state.priorityWork+state.probeChecks≤state.hookCredits+
      32*(state.arrivals+state.largeRevisits+state.pops+state.rowWrites)+289*state.weightedPops := by
  let out := run q p D δ ε slot routing compare
  let s := out.carry
  have fee := out.valid.priority
  have small := out.valid.smallPaid
  have checks := out.valid.probesPaid
  have arrivals := out.valid.base.2.2
  change s.priorityWork≤32*(s.drained+s.revisits+s.pops+s.rowWrites)+257*s.weightedPops at fee
  change s.revisits≤s.largeRevisits+s.weightedPops at small
  change s.probeChecks≤s.hookCredits at checks
  change NativeSoftBodyPending.volume s.inbox+s.drained≤s.arrivals at arrivals
  change s.priorityWork+s.probeChecks≤s.hookCredits+32*(s.arrivals+s.largeRevisits+s.pops+s.rowWrites)+289*s.weightedPops
  omega

/-- Eliminate the per-call and per-pop logarithmic counters by the number
of installed physical ticket addresses. Large-generation traffic remains
visible in this bound. -/
theorem priority_capacity (compare : DecidableLE ℝ) :
    let out := run q p D δ ε slot routing compare
    let s := out.carry
    let depth := (extent).log2+1
    s.priorityWork+s.probeChecks≤out.book.next*depth+
      32*(s.arrivals+s.largeRevisits+s.pops+s.rowWrites)+289*(depth*s.pops) := by
  let out := run q p D δ ε slot routing compare
  let s := out.carry
  let depth := (extent).log2+1
  have bound := priority_bound q p D δ ε slot routing compare
  have calls := out.valid.hookBound
  have pops := out.valid.popBound
  change s.priorityWork+s.probeChecks≤s.hookCredits+32*(s.arrivals+s.largeRevisits+s.pops+s.rowWrites)+289*s.weightedPops at bound
  change s.hookCredits≤out.book.next*depth at calls
  change s.weightedPops≤depth*s.pops at pops
  change s.priorityWork+s.probeChecks≤out.book.next*depth+32*(s.arrivals+s.largeRevisits+s.pops+s.rowWrites)+289*(depth*s.pops)
  omega

/-- Retirements are unique across every callback and root. Each actual
internal-row write belongs to a completed ticket and is charged to its
registered adjacency length. Unused physical slots contribute nothing. -/
theorem retirement_stock (compare : DecidableLE ℝ) :
    let out := run q p D δ ε slot routing compare
    out.carry.pops≤extent ∧ out.carry.rowWrites≤NativeSoftBodyHeapClosure.rowVolume (addr) (degree) ∧
      out.carry.largeRevisits≤out.book.next*(extent) := by
  let out := run q p D δ ε slot routing compare
  exact ⟨out.valid.popStock.trans (NativeSoftBodyHeapClosure.stock_le (addr) _),
    out.valid.rowStock.trans (NativeSoftBodyHeapClosure.stock_capacity (addr) _ _),out.valid.revisitBound⟩

/-- The sparse sum of completed adjacency lengths uses only real registered
rows. Padding slots that decode to a fallback copy cannot multiply its
degree, and both orientations and parallel incidences keep their IDs. -/
theorem row_bound (compare : DecidableLE ℝ) :
    (run q p D δ ε slot routing compare).carry.rowWrites≤(registrations).length := by
  have used := (retirement_stock q p D δ ε slot routing compare).2.1
  let records := registrations
  let key := fun x : NativeCopiedRows.Registered (HardeningPipeline.edges q.numerical) (2*capacity q D) =>
    if x.op.passive then some x.tail.index else none
  let tab := BusinessIndex.bucketed key records
  let pool : Finset (Fin (extent)) := Finset.univ.filter (fun i => (addr).slot ((addr).decode i)=i)
  have at_ (i : Fin (extent)) (inside : i∈pool) : (degree) ((addr).decode i)=(tab.get i).length := by
    have eq := (Finset.mem_filter.mp inside).2
    change ((tab.get ((addr).slot ((addr).decode i))).map _).length=_
    rw [eq,List.length_map]
  have paid := NativeBucketVolume.bucket_mass key records
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at paid
  apply used.trans
  change (∑i∈pool,(degree) ((addr).decode i))≤records.length
  calc
    _ = ∑i∈pool,(tab.get i).length := Finset.sum_congr rfl at_
    _ ≤ ∑i : Fin (extent),(tab.get i).length := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ ≤ _ := paid

/-- A closed bound for priority service. The fallback term counts the
largest possible survivor frontier at each physical callback. -/
theorem priority_static (compare : DecidableLE ℝ) :
    let out := run q p D δ ε slot routing compare
    let d := (extent).log2+1
    out.carry.priorityWork+out.carry.probeChecks≤out.book.next*d+
      32*(out.carry.arrivals+out.book.next*(extent)+(extent)+NativeSoftBodyHeapClosure.rowVolume (addr) (degree))+
      289*(d*(extent)) := by
  let out := run q p D δ ε slot routing compare
  let d := (extent).log2+1
  let volume := NativeSoftBodyHeapClosure.rowVolume (addr) (degree)
  obtain ⟨pops,rows,large⟩ := retirement_stock q p D δ ε slot routing compare
  change out.carry.pops≤extent at pops
  change out.carry.rowWrites≤volume at rows
  change out.carry.largeRevisits≤out.book.next*(extent) at large
  have weighted := Nat.mul_le_mul_left d pops
  have bound := priority_capacity q p D δ ε slot routing compare
  change out.carry.priorityWork+out.carry.probeChecks≤out.book.next*d+
    32*(out.carry.arrivals+out.carry.largeRevisits+out.carry.pops+out.carry.rowWrites)+289*(d*out.carry.pops) at bound
  change out.carry.priorityWork+out.carry.probeChecks≤out.book.next*d+
    32*(out.carry.arrivals+out.book.next*(extent)+(extent)+volume)+289*(d*(extent))
  omega

/-- Every accessible saved header originates from an actual earlier
clock opening in the last retained root. Across the whole agenda,
physical header writes are bounded by allocated root packet slots. -/
theorem warm_headers (compare : DecidableLE ℝ) :
    let a := (run q p D δ ε slot routing compare).carry.warm
    a.writes≤a.capacity ∧ a.writes≤a.cold ∧ a.cold≤a.calls ∧
      ∃xs,NativeSoftBodyWarmProgram.History xs a.last.2 ∧ ∀i h,a.last.2.headers.get i=some h →
        ∃c∈xs,NativeSoftBodyWarmProgram.Call.opens c i h ∧ c.inherits h := by
  let out := run q p D δ ε slot routing compare
  have ok := out.valid.warm
  obtain ⟨xs,hist⟩ := ok.last
  refine ⟨ok.slots,ok.writes,ok.tested,xs,hist,?_⟩
  intro i h seen
  obtain ⟨c,mem,launched⟩ := NativeSoftBodyWarmProgram.opening_in _ hist i h seen
  exact ⟨c,mem,launched,NativeSoftBodyWarmProgram.grid_edge c i h launched⟩

/-- In each root returned by this solver, an observed shallow warm exit
contains the earlier deep callback's key and excludes the later deep
callback's key. The addresses and tagged cut are read from the actual
samples of this opened root. -/
theorem warm_bracket (compare : DecidableLE ℝ) (entry : {e // e∈(run q p D δ ε slot routing compare).opened})
    (v : NativeVirtualTree.View (NativeQuotedMemoryService.tree q p D δ ε slot
      (routing entry.val.job entry.val.listed) entry.val.job entry.val.listed)) (spine : NativeWarmPaths.Spine v.tree)
    (early middle late : NativePhysicalCalendar.Sample H H _) (a b c : MarkTree.Site v.tree)
    (chronology : [late,middle,early].Sublist (NativeSoftBodyWarmChronology.readings entry.val))
    (first : v.site a=early.reading.address) (here : v.site b=middle.reading.address) (last : v.site c=late.reading.address)
    (deeperFirst : spine.position b<spine.position a) (deeperLast : spine.position b<spine.position c) :
    let cut := NativeSoftBodyWarmChronology.cut v spine b middle.reading
    cut.Admits early.reading.event.key ∧ ¬cut.Admits late.reading.event.key :=
  NativeSoftBodyWarmChronology.bracket v spine (NativeSoftBodyWarmChronology.recorded entry.val)
    early middle late chronology a b c first here last deeperFirst deeperLast

end UndirectedSSSP.NativeRetainedQuotedAgenda
