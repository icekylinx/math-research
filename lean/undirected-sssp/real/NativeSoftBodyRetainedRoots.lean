import NativeSoftBodyHandleOffsets
import NativeSoftBodyIndexedRoots
import NativeSoftBodyPositions
import NativeSoftBodyCarryLeaf
import NativeSoftBodyRetainedAgenda

/-! The concrete root pass uses the shared activation/quote tables and
the shared directed writer index. Passive closure selects the observer's
own physical roster. The semantic entry retains the exact native state. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeSoftBodyRetainedRoots
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativePhysicalCalendar (Sample)
open NativeCappedShape (Own)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
open NativeSoftBodyMemory (owner bank begin)
open NativeSoftBodyEntries (Entry)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open NativeSoftBodyIndexedRoots (writer spec)
open IndexedPassiveRetirement (TicketOrder)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "R" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "Pr" => NativeCappedMemoryForest.Prepared q p D δ ε slot
local notation "E" => Entry q p D δ ε slot
local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement
local notation "extent" => 8*q.addresses.size*(2*capacity q D)
local notation "task" => NativeCappedMemoryForest.task q p D δ ε slot
local notation "program" => NativeMemoryPhysicalProgram.compile q p D δ ε slot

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
  let home := j.original.location
  let family := NativeSoftBodyBusiness.atSite home (R) index (owner (T))
  let job := task j pr.listed pr.code.geometry.reserve
  let cached := {j.original with force:=fun _ => pr.force}
  have same : cached=job := by
    have eq : pr.force=fun a => NativeCalibratedWindows.roleForce (geometry q p)
        (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) a.role := funext pr.force_eq
    simp only [cached,eq,job,NativeCappedMemoryForest.task,NativeClockMemory.attach]
  let slots := NativeColdMount.slots q p D δ ε slot j pr.listed
  let which := fun x => (home.handle x).bind (owner (T))
  let orders := fun x => dir.menu (which x)
  have correct (x : MarkTree.Site j.original.tree) : (orders x).entries.toList=(family x).tickets := dir.menu_entries (which x)
  have assigned (x : MarkTree.Site j.original.tree) : NativeSoftBodyFrontierTransaction.Scope (addr) (own) (orders x) (which x) :=
    dir.assigned (which x)
  have narrow (x : MarkTree.Site j.original.tree) (t : H) : ((orders x).positions t).length≤1 :=
    NativeSoftBodyFastRows.narrow (addr) index dir (NativeSoftBodyFastRows.physical (T) (L).placement) (which x) t
  have mono (t : H) : Monotone (home.ports.adjust t) := by
    intro u v le
    change j.original.location.ports.adjust t u≤j.original.location.ports.adjust t v
    have listed : j∈(L).jobs := pr.listed
    obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
    obtain ⟨sites,live,equal⟩ := (NativeFiberJobs.shape ..).mp hit
    rw [equal]
    exact NativeCopiedRows.adjust_order _ _ t le
  have rooted (t : H) : (roots).get ((addr).slot t)≤home.ports.ticketRoot t := by
    change (roots).get t.index≤j.original.location.ports.ticketRoot t
    rw [NativeCopiedForest.rootTable_read]
    have listed : j∈(L).jobs := pr.listed
    obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
    obtain ⟨sites,live,equal⟩ := (NativeFiberJobs.shape ..).mp hit
    rw [equal]
    exact le_rfl
  let page := fun x => (dir.page (which x)).val
  have fresh (x : MarkTree.Site j.original.tree) : NativeSoftBodyHeapClosure.Empty (orders x) (page x) := (dir.page (which x)).property
  let dispatch := fun x => writer (rows:=(R)) (family:=family x) rfl pr.writer
  let vis := NativeSoftBodyCarryLeaf.visitor slots home family
  let key := IndexedRootForest.quoted compare (roots) idx cached book
  let win := ArchiveRoot.extrema cached.handles key
  let s := NativeColdPhysical.mount slots (NativePhysicalCalendar.initial (tree:=j.original.tree) book key win.1)
  let out := NativeCappedKernel.begin slots pr.code.code.leaders vis pr.code.code.program win.1 ⟨win.2,true⟩ s
  let cuts := NativeSoftBodyActiveFrames.source j.original.tree
  let ordinal (a : H) := NativeSoftBodyHandleOffsets.read offsets ((addr).slot a) j.root.val (fun _ => OrderedCuts.rank (j.original.location.address a))
  have ranked (a : H) : ordinal a=OrderedCuts.rank (home.address a) := by
    exact NativeSoftBodyHandleOffsets.read_job q p D δ ε slot (addr) offsets packed j pr.listed a _ rfl
  let table := pr.code.geometry.packets
  let reserve := pr.code.geometry.reserve
  let widths := NativeClockMemory.positive q p D δ ε slot j pr.listed
  let rendering := (NativeColdGeometry.build reserve (NativeColdGeometry.read slots.names) none 0 0 j.original.tree widths).view
  have made : NativeColdBuild.build table reserve slots.names j.original.tree widths=some pr.code.code := by
    change NativeCappedMemory.prepare q p D δ ε slot pr.code.geometry.packets pr.code.geometry.reserve j pr.listed=some pr.code.code
    rw [pr.code_eq]
    exact NativeMemoryPhysicalProgram.compiled q p D δ ε slot j pr.listed
  have regs := NativeSoftBodyFusedProgram.build table reserve slots.names j.original.tree widths made
  let act := NativeSoftBodyCarryLeaf.fusedRoot (addr) (own) (roots).get (degree) slots home family which orders correct (fun _ _ => rfl) page fresh assigned narrow mono rooted dispatch cuts ordinal ranked rendering
    (NativeColdMount.inverse q p D δ ε slot j pr.listed) table pr.code.code regs win.1 ⟨win.2,true⟩ s
  let concrete := act.eval carry
  have executed : concrete.1=out ∧ NativeSoftBodyFrontierTransaction.Valid (addr) (own) (roots).get (degree) out.1.store.machine.body concrete.2 :=
    act.correct carry storage trivial
  have changed : vis=NativeSoftBodyMemory.visitor q p D δ ε slot j pr.listed := by subst index;rfl
  have prices : key=cached.quote book := IndexedRootForest.quoted_exact compare (roots) idx cached book valid
  have cfg : cached.initial book=job.initial book := by
    unfold NativeRootForest.Job.initial
    rw [show cached.quote book=job.quote book from congrArg (·.quote book) same,
      show cached.opening book=job.opening book from congrArg (·.opening book) same]
    rfl
  have result : out.1=(begin q p D δ ε slot j pr.listed book).1 := by
    dsimp only [out,s,win]
    rw [changed,prices]
    change (NativeCappedKernel.begin _ _ _ _ (cached.opening book) (cached.cap book) (NativeColdPhysical.mount slots (cached.initial book))).1=_
    rw [cfg,show cached.opening book=job.opening book from congrArg (·.opening book) same,
      show cached.cap book=job.cap book from congrArg (·.cap book) same]
    let execute (code : NativeMemoryPhysicalProgram.Program G (NativeCappedMemory.anchors q p D) j.original.tree) :=
      let attached := task j pr.listed code.geometry.reserve
      (NativeCappedKernel.begin slots code.code.leaders (NativeSoftBodyMemory.visitor q p D δ ε slot j pr.listed)
        code.code.program (attached.opening book) (attached.cap book) (NativeColdPhysical.mount slots (attached.initial book))).1
    exact congrArg execute pr.code_eq
  let e : E := ⟨j,pr.listed,book,concrete.1.1,(congrArg Prod.fst executed.1).trans result,j.named ▸ enabled,good.1,good.2⟩
  exact ⟨e,concrete.2,rfl,rfl,e.segment.1,by change NativeSoftBodyFrontierTransaction.Valid _ _ (roots).get (degree) concrete.1.1.store.machine.body concrete.2;rw [executed.1];exact executed.2,e.records.1.sound,e.effects.reads.1⟩

def run (compare : DecidableLE ℝ) :
    NativeSoftBodyRetainedAgenda.Outcome (spec q p D δ ε slot) (L).seeds (agrees) (L).jobs (GraphForest.initial (A:=H) (L).source) := by
  let book := GraphForest.initial (A:=H) (L).source
  let prepared := NativeCappedMemoryForest.jobs q p D δ ε slot
  let index := NativeArchiveIndex.empty D.count (extent)
  let bodies := bank q p D δ ε slot
  let dir := NativeSoftBodyPositions.prepare (addr) bodies
  let offsets := NativeSoftBodyHandleOffsets.bank q p D δ ε (NativeMemoryRegistration.micro q) (addr)
  let start := NativeSoftBodyFrontierTransaction.start (b:=(geometry q p).bodyCount) (addr) book
  let out := NativeSoftBodyRetainedAgenda.run (spec q p D δ ε slot) (L).seeds (agrees) (roots) compare
    (openRoot q p D δ ε slot compare bodies rfl dir offsets rfl) prepared book index start
    ⟨NativeArchiveIndex.empty_agrees _,fun _ no => by cases no⟩ (NativeSoftBodyFrontierTransaction.initial (addr) (own) (roots).get (degree) book (fun _ => rfl)) (fun _ no => by cases no)
    ⟨PhysicalBusiness.initial_sound _ _ _ (L).source rfl,(fun _ no => by cases no),(fun _ no => by cases no),(fun _ no => by cases no)⟩
  exact NativeCappedMemoryForest.jobs_exact q p D δ ε slot ▸ out

end UndirectedSSSP.NativeSoftBodyRetainedRoots
