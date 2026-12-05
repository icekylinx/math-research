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
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "E" => Entry q p D δ ε slot routing
local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement
local notation "extent" => 8*q.addresses.size*(2*capacity q D)
local notation "force_" => fun (a : H) => NativeCalibratedWindows.roleForce (geometry q p) (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) a.role

local notation "addr" => NativeCopiedForest.addressing (L).source
local notation "own" => fun i => owner (T) ((addr).decode i)
local notation "agrees" => fun carry book => NativeSoftBodyFrontierTransaction.Valid (addr) (own) (roots).get book carry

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

def openRoot (compare : DecidableLE ℝ) (index : NativeSoftBodyBusiness.Index (R) (owner (T))) (bankEq : index=bank q p D δ ε slot)
    (dir : NativeSoftBodyPositions.Directory (addr) index) (offsets : Vector (Option (Nat×Nat)) (extent))
    (packed : offsets=NativeSoftBodyHandleOffsets.bank q p D δ ε (NativeMemoryRegistration.micro q) (addr))
    (words : Vector (List (NativeSoftBodySlotTape.Word H)) D.count) (decoded : words=NativeSoftBodySlotTape.bank q p D δ ε) :
    NativeCappedObserverAgenda.Open (schedule q p D δ ε slot routing) (L).seeds (agrees) (roots) := by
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
  let act := NativeSoftBodyCarryLeaf.fusedRoot (addr) (own) (roots).get slots loc family which orders correct page fresh assigned narrow mono rooted dispatch cuts ordinal ranked rendering
    (NativeQuotedRootCalendar.inverse q p D δ ε slot (routing j pr.listed) j pr.listed) table code regs win.1 ⟨win.2,true⟩ start
  let concrete := act.eval carry
  have step : concrete.1=out ∧ NativeSoftBodyFrontierTransaction.Valid (addr) (own) (roots).get out.1.store.machine.body concrete.2 :=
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
  refine ⟨e,concrete.2,rfl,rfl,e.segment.1,?_,e.records.1.sound,e.effects.reads.1⟩
  change NativeSoftBodyFrontierTransaction.Valid (addr) (own) (roots).get concrete.1.1.store.machine.body concrete.2
  rw [step.1];exact step.2

def run (compare : DecidableLE ℝ) :
    NativeSoftBodyRetainedAgenda.Outcome (spec q p D δ ε slot routing) (L).seeds (agrees) (L).jobs (GraphForest.initial (A:=H) (L).source) := by
  let book := GraphForest.initial (A:=H) (L).source
  let stream := NativeSoftBodyHandleOffsets.stream q p D δ ε (NativeMemoryRegistration.micro q)
  let words := NativeSoftBodySlotTape.partition D.count (fun a : H => a.role.role.real) stream
  let prepared := packedJobs q p D δ ε slot words rfl
  let index := NativeArchiveIndex.empty D.count (extent)
  let bodies := bank q p D δ ε slot
  let dir := NativeSoftBodyPositions.prepare (addr) bodies
  let offsets := NativeMergePointers.scatter (stream.map (fun (a,w) => ((addr).slot a,w)))
  let start := NativeSoftBodyFrontierTransaction.start (b:=(geometry q p).bodyCount) (addr) book
  let out := NativeSoftBodyRetainedAgenda.run (schedule q p D δ ε slot routing) (L).seeds (agrees) (roots) compare
    (openRoot q p D δ ε slot routing compare bodies rfl dir offsets rfl words rfl) prepared book index start
    ⟨NativeArchiveIndex.empty_agrees _,fun _ no => by cases no⟩ (NativeSoftBodyFrontierTransaction.initial (addr) (own) (roots).get book (fun _ => rfl)) (fun _ no => by cases no)
    ⟨PhysicalBusiness.initial_sound _ _ _ (L).source rfl,(fun _ no => by cases no),(fun _ no => by cases no),(fun _ no => by cases no)⟩
  have history := booked q p D δ ε slot routing out.trace
  have eq : prepared.map (schedule q p D δ ε slot routing).job=(L).jobs := packed_jobs q p D δ ε slot words rfl
  exact ⟨⟨out.book,out.opened,out.checks,out.serialChecks,out.writes,eq ▸ history,eq ▸ out.tested,
    out.examined,out.growth,out.final_valid⟩,out.carry,out.valid⟩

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

end UndirectedSSSP.NativeRetainedQuotedAgenda
