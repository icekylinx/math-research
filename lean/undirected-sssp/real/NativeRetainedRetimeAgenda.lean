import NativeRetimeForestAgenda
import NativeRetimeRootCalendar
import NativeSoftBodyHandleOffsets
import NativeSoftBodyRefinement

/-! The normalized physical forest executes the sparse, stable handled-heap
closure at its real callbacks. Root changes preserve the finite raw store
and both generations of deferred tickets. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeRetainedRetimeAgenda
open NativeRetimeForestAgenda (Prepared jobs spec jobs_exact)
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeRetimeForestEntries (Entry)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
open NativeSoftBodyMemory (owner bank)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "R" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "E" => Entry q p D δ ε slot
local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement
local notation "extent" => 8*q.addresses.size*(2*capacity q D)
local notation "force_" => fun (a : H) => NativeCalibratedWindows.roleForce (geometry q p) (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) a.role
local notation "compile" => NativeRetimeMemoryService.compile q p D δ ε slot
local notation "roads" => NativeMemoryPhysicalRoutes.roads q p D

local notation "addr" => NativeCopiedForest.addressing (L).source
local notation "own" => fun i => owner (T) ((addr).decode i)
local notation "degree" => fun t => ((R).internal t).length
local notation "agrees" => fun carry book => NativeSoftBodyFrontierTransaction.Valid (addr) (own) (roots).get (degree) book carry

def openRoot (compare : DecidableLE ℝ) (index : NativeSoftBodyBusiness.Index (R) (owner (T))) (bankEq : index=bank q p D δ ε slot)
    (dir : NativeSoftBodyPositions.Directory (addr) index) (offsets : Vector (Option (Nat×Nat)) (extent))
    (packed : offsets=NativeSoftBodyHandleOffsets.bank q p D δ ε (NativeMemoryRegistration.micro q) (addr)) :
    NativeCappedObserverAgenda.Open (spec q p D δ ε slot) (L).seeds (agrees) (roots) := by
  intro pr book idx carry valid storage enabled good
  let j := pr.job
  let loc := NativeRetimeMemoryService.location q p D δ ε slot j pr.listed
  let τ := NativeRetimeMemoryService.tree q p D δ ε slot j pr.listed
  let family := NativeSoftBodyBusiness.atSite loc (R) index (owner (T))
  let slots := NativeColdMount.slots q p D δ ε slot j pr.listed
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
  let out := NativeCappedKernel.begin slots pr.code.leaders vis pr.code.program win.1 ⟨win.2,true⟩ start
  let fit := NativeRetimeMemoryService.payment q p D δ ε slot j pr.listed
  let cuts := NativeSoftBodyActiveFrames.source τ
  let ordinal (a : H) := NativeSoftBodyHandleOffsets.read offsets ((addr).slot a) j.root.val (fun _ => OrderedCuts.rank (j.original.location.address a))
  have ranked (a : H) : ordinal a=OrderedCuts.rank (loc.address a) := by
    rw [NativeRetimeMemoryService.ordinal]
    exact NativeSoftBodyHandleOffsets.read_job q p D δ ε slot (addr) offsets packed j pr.listed a _ rfl
  let table := NativeRetimeMemoryService.packets q p D δ ε slot j pr.listed
  let reserve := NativePhysicalReserveTable.reserve (roads) j.original.tree j.original.location.handle
  let widths := NativeRetimeMemoryService.widths q p D δ ε slot j pr.listed
  let rendering := (NativeColdGeometry.build reserve (NativeColdGeometry.read slots.names) none 0 0 τ widths).view
  have made : NativeColdBuild.build table reserve slots.names τ widths=some pr.code := by
    rw [pr.code_eq]
    exact (Option.some_get (NativeRetimeMemoryService.prepares q p D δ ε slot j pr.listed)).symm
  have regs := NativeSoftBodyFusedProgram.build table reserve slots.names τ widths made
  let act := NativeSoftBodyCarryLeaf.fusedRoot (addr) (own) (roots).get (degree) slots loc family which orders correct (fun _ _ => rfl) page fresh assigned narrow mono rooted dispatch cuts ordinal ranked rendering
    (NativeRetimeRootCalendar.inverse q p D δ ε slot j pr.listed) table pr.code regs win.1 ⟨win.2,true⟩ start
  let concrete := act.eval carry
  have step : concrete.1=out ∧ NativeSoftBodyFrontierTransaction.Valid (addr) (own) (roots).get (degree) out.1.store.machine.body concrete.2 :=
    act.correct carry storage trivial
  let state := NativeRetimeProjection.state fit concrete.1.1
  have changed : vis=NativeRetimeMemoryService.visitor q p D δ ε slot j pr.listed := by subst index;rfl
  let rad := NativePhysicalReserveTable.reserve (roads) j.original.tree j.original.location.handle
  let task := NativeCappedMemoryForest.task q p D δ ε slot j pr.listed rad
  have prices : key=task.quote book := by
    rw [show key=cached.quote book from IndexedRootForest.quoted_exact compare (roots) idx cached book valid]
    change ArchiveRoot.key j.original.location.ports (fun _ => pr.force) book=_
    rw [pr.force_eq]
    rfl
  have result : state=NativeRetimeRootRecords.run q p D δ ε slot j pr.listed book := by
    dsimp only [state]
    rw [step.1]
    dsimp only [out,start,win]
    rw [changed,prices,pr.code_eq]
    rfl
  let e : E := ⟨j,pr.listed,book,state,result,j.named ▸ enabled,good.1,good.2⟩
  refine ⟨e,concrete.2,rfl,rfl,e.segment.1,?_,e.records.1.sound,e.effects.reads.1⟩
  change NativeSoftBodyFrontierTransaction.Valid (addr) (own) (roots).get (degree) concrete.1.1.store.machine.body concrete.2
  rw [step.1];exact step.2

def run (compare : DecidableLE ℝ) :
    NativeSoftBodyRetainedAgenda.Outcome (spec q p D δ ε slot) (L).seeds (agrees) (L).jobs (GraphForest.initial (A:=H) (L).source) := by
  let book := GraphForest.initial (A:=H) (L).source
  let prepared := jobs q p D δ ε slot
  let index := NativeArchiveIndex.empty D.count (extent)
  let bodies := bank q p D δ ε slot
  let dir := NativeSoftBodyPositions.prepare (addr) bodies
  let offsets := NativeSoftBodyHandleOffsets.bank q p D δ ε (NativeMemoryRegistration.micro q) (addr)
  let start := NativeSoftBodyFrontierTransaction.start (b:=(geometry q p).bodyCount) (addr) book
  let out := NativeSoftBodyRetainedAgenda.run (spec q p D δ ε slot) (L).seeds (agrees) (roots) compare
    (openRoot q p D δ ε slot compare bodies rfl dir offsets rfl) prepared book index start
    ⟨NativeArchiveIndex.empty_agrees _,fun _ no => by cases no⟩ (NativeSoftBodyFrontierTransaction.initial (addr) (own) (roots).get (degree) book (fun _ => rfl)) (fun _ no => by cases no)
    ⟨PhysicalBusiness.initial_sound _ _ _ (L).source rfl,(fun _ no => by cases no),(fun _ no => by cases no),(fun _ no => by cases no)⟩
  exact jobs_exact q p D δ ε slot ▸ out

private theorem entries (x y : E) (job : x.job=y.job) (prior : x.before=y.before) : x=y := by
  cases x with
  | mk j reg before state ran active sound hist =>
    cases y with
    | mk k listed book rest loop hot ok story =>
      dsimp only at job prior
      subst k;subst book
      cases ran;cases loop;rfl

theorem actual (compare : DecidableLE ℝ) :
    let retained := run q p D δ ε slot compare
    let ref := NativeRetimeForestAgenda.run q p D δ ε slot compare
    retained.opened=ref.opened ∧ retained.book=ref.book ∧
      retained.carry.priorityWork≤retained.carry.priorityBudget ∧
      NativeSoftBodyPending.volume retained.carry.inbox+retained.carry.drained≤retained.carry.arrivals := by
  intro retained ref
  let S := spec q p D δ ε slot
  have active (e : E) : GraphForest.rootEnabled (L).seeds (S.before e) (S.root (S.declared e)).val=true :=
    e.job.named.symm ▸ e.active
  have eq := NativeSoftBodyRefinement.deterministic active (entries q p D δ ε slot) retained.trace ref.trace rfl rfl
  exact ⟨eq.1,eq.2,retained.valid.metered,retained.valid.base.2.2⟩

end UndirectedSSSP.NativeRetainedRetimeAgenda
