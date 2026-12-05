import NativePreparedQuotedProbeJournal
import NativeSoftBodyLocalArchive
import NativeSoftBodyHomeOrdered
import NativeSoftBodyReplayProjection
import NativeSoftBodyGrowingPrepared
import NativeSoftBodyGrowingAccounts
import NativeSoftBodyRetainedAgenda
import NativeSoftBodyFastRows

/-! Original registered roots with two dated notifications per physical ticket,
a current-root body guard, and native donor actions within the actual capped
kernel. The ordered activation pass retains both physical calendars and the
actual work reported by the body guard and transaction journals. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2800000
namespace UndirectedSSSP.NativeSoftBodyLocalAgenda
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeSoftBodyGrowingPrepared (Prepared)
open NativePreparedQuotedEntries (Entry)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
open NativeSoftBodyMemory (owner)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (cfg : NativePreparedQuotedLayout.Configuration q p D)
variable (routing : NativePreparedQuotedRouting.Family q p D cfg)
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg
local notation "R" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "E" => Entry q p D cfg routing
local notation "Pr" => Prepared q p D cfg routing
local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement
local notation "extent" => 8*q.addresses.size*(2*capacity q D)
local notation "addr" => NativeCopiedForest.addressing (L).source
local notation "own" => fun i => owner (T) ((addr).decode i)
local notation "degree" => fun t => ((R).internal t).length
local notation "bodies" => NativePreparedQuotedLayout.bank q p D cfg
local notation "Saved" => NativeSoftBodyLocalArchive.State (extent) (geometry q p).bodyCount D.count
local notation "agrees" => fun (s : Saved) book => NativeSoftBodyLocalArchive.Ready (addr) (own) (roots).get (degree) (R).tickets book s
local notation "spec_" => NativeSoftBodyGrowingAgenda.spec q p D cfg routing
local notation "seedTable" => NativeSoftBodyHomeDirectory.table (addr) (roots).get D.count (R).tickets

def cells (i : Fin D.count) :=
  let tab := NativeSoftBodyHomeDirectory.rows (own) (roots).get i (seedTable)
  ((List.finRange (geometry q p).bodyCount).map (fun j => (tab.get j).length)).sum

local notation "receipt" => fun (e : E) =>
  (⟨e.job.root.val,NativePreparedQuotedProbeJournal.count q p D cfg routing e,cells q p D cfg e.job.root⟩ : NativeSoftBodyLocalArchive.Sample)

private theorem root_eq (j : J) (listed : j∈(L).jobs) : j.original.location.ports.root=j.root.val := by
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,read,rfl⟩ := (NativeFiberJobs.shape ..).mp found
  rfl

def openRoot (compare : DecidableLE ℝ) (dir : NativeSoftBodyPositions.Directory (addr) (bodies))
    (ranks : Vector (Nat×Nat) (extent)) (numbered : ranks=NativeSoftBodyGrowingPrepared.positions q p D cfg)
    (seeds : Vector (List (NativeSoftBodyHomeCalendar.Event (extent))) D.count) (dated : seeds=(seedTable))
    :
    NativeSoftBodyHomeOrdered.Open (spec_) (L).seeds (agrees) (roots) (fun s : Saved => s.last) (fun s : Saved => s.samples) (receipt) := by
  intro pr book idx saved valid storage forward enabled good
  let j := pr.job
  let awake := NativeSoftBodyLocalArchive.wake (own) j.root saved
  obtain ⟨opened,through⟩ := NativeSoftBodyLocalArchive.wokeAt (addr) (own) (roots).get (degree) (R).tickets j.root saved book storage forward
  let quotes := routing j pr.listed
  let fit := NativePreparedQuotedService.payment q p D cfg quotes j pr.listed
  let loc := NativePreparedQuotedService.location q p D cfg quotes j pr.listed
  let tree := NativePreparedQuotedService.tree q p D cfg quotes j pr.listed
  let slots := NativePreparedQuotedLayout.slots q p D cfg j pr.listed
  let family := NativeSoftBodyBusiness.atSite loc (R) (bodies) (owner (T))
  let which := fun x => (loc.handle x).bind (owner (T))
  let orders := fun x => dir.menu (which x)
  have ordered (x : MarkTree.Site tree) : (orders x).entries.toList=(family x).tickets := dir.menu_entries (which x)
  have assigned (x : MarkTree.Site tree) : NativeSoftBodyFrontierTransaction.Scope (addr) (own) (orders x) (which x) :=
    dir.assigned (which x)
  have narrow (x : MarkTree.Site tree) (t : H) : ((orders x).positions t).length≤1 :=
    NativeSoftBodyFastRows.narrow (addr) (bodies) dir (NativeSoftBodyFastRows.physical (T) (L).placement) (which x) t
  have mono (t : H) : Monotone (loc.ports.adjust t) := by
    intro l r le
    change j.original.location.ports.adjust t l≤j.original.location.ports.adjust t r
    rw [NativePreparedQuotedPayments.price q p D cfg j pr.listed,NativePreparedQuotedPayments.price q p D cfg j pr.listed]
    exact NativeCopiedRows.adjust_order _ _ t le
  have rooted (t : H) : (roots).get ((addr).slot t)≤loc.ports.ticketRoot t := by
    change (roots).get t.index≤j.original.location.ports.ticketRoot t
    rw [NativeCopiedForest.rootTable_read,NativePreparedQuotedPayments.home q p D cfg j pr.listed]
    exact le_rfl
  let page := fun x => (dir.page (which x)).val
  have fresh (x : MarkTree.Site tree) : NativeSoftBodyHeapClosure.Empty (orders x) (page x) := (dir.page (which x)).property
  let writer := fun x => NativeSoftBodyIndexedRoots.writer (rows:=(R)) (family:=family x) rfl pr.writer
  let vis := NativeSoftBodyCarryLeaf.visitor slots loc family
  let cached := {j.original with force:=fun _ => pr.force}
  let key := IndexedRootForest.quoted compare (roots) idx cached book
  let win := ArchiveRoot.extrema cached.handles key
  let initial := NativeColdPhysical.mount slots (NativePhysicalCalendar.initial (tree:=tree) book key win.1)
  let program := pr.machine.code
  let view := pr.machine.view
  let ordinal (a : H) := NativeSoftBodyGrowingPrepared.ordinal ranks ((addr).slot a) j.root.val
  have rank (a : H) : ordinal a=OrderedCuts.rank (loc.address a) := by
    change NativeSoftBodyGrowingPrepared.ordinal ranks _ _=_
    rw [numbered];exact NativeSoftBodyGrowingPrepared.ranked q p D cfg routing j pr.listed a
  have inverse (x : MarkTree.Site tree) (a : H) (at_ : loc.handle x=some a) : loc.address a=x := by
    have named : j.original.location.handle (NativeRetimePayment.backward fit x)=some a := at_
    exact (congrArg (NativeRetimePayment.forward fit) (NativePreparedQuotedLayout.inverse q p D cfg j pr.listed _ _ named)).trans
      (NativeRetimePayment.onto fit x)
  have exactRoot : j.root.val=loc.ports.root := (root_eq q p D cfg j pr.listed).symm
  have subset (x : MarkTree.Site tree) (t : H) (listed : t∈(orders x).entries.toList) : t∈(R).tickets := by
    rw [ordered] at listed
    change t∈(NativeSoftBodyBusiness.scope (R) (bodies) (which x)).tickets at listed
    cases eq : which x with
    | none => rw [eq] at listed;exact False.elim (List.not_mem_nil listed)
    | some j => rw [eq] at listed;exact ((NativeSoftBodyBusiness.tickets (R) (bodies) j t).mp listed).1
  let slab := seeds.get j.root
  let tab := NativeSoftBodyHomeDirectory.rows (own) (roots).get j.root seeds
  let plans := NativeSoftBodyLocalTemplates.build (addr) loc which slots tab
  let numbers := NativeSoftBodyLocalNumbers.scatter tab awake.numbers
  have count : numbers.writes=awake.numbers.writes+((List.finRange (geometry q p).bodyCount).map
      (fun b => (tab.get b).length)).sum := NativeSoftBodyLocalNumbers.writes tab awake.numbers
  have sizes : NativeSoftBodyLocalFinish.cells plans=((List.finRange (geometry q p).bodyCount).map (fun b => (tab.get b).length)).sum :=
    NativeSoftBodyLocalTemplates.total (addr) loc which slots tab
  have equalNumbers : numbers.writes=awake.numbers.writes+NativeSoftBodyLocalFinish.cells plans := by rw [sizes];exact count
  have built : tab=NativeSoftBodyHomeDirectory.rows (own) (roots).get j.root (seedTable) :=
    congrArg (NativeSoftBodyHomeDirectory.rows (own) (roots).get j.root) dated
  let out := NativeSoftBodyLocalRoot.run (addr) (own) (roots).get (degree) slots loc family which orders ordered
    (fun _ _ => rfl) page fresh assigned narrow mono rooted writer pr.machine.source ordinal rank view inverse compare plans numbers (R).tickets
    subset pr.machine.table program pr.machine.consistent win.1 ⟨win.2,true⟩ initial awake.replay.retained.raw
  have checked := NativeSoftBodyLocalRoot.actual (addr) (own) (roots).get (degree) slots loc family which orders ordered
    (fun _ _ => rfl) page fresh assigned narrow mono rooted writer pr.machine.source ordinal rank view inverse compare plans numbers (R).tickets
    subset pr.machine.table program pr.machine.consistent win.1 ⟨win.2,true⟩ initial awake.replay.retained.raw
    opened.raw (show NativeSoftBodyHomeCoverage.Past (addr) (own) (roots).get (R).tickets (loc.ports.root+1) awake.replay.retained.raw from
      by simpa only [through,exactRoot] using opened.past) opened.parked
  let reference := NativeCappedKernel.begin slots program.leaders vis program.program win.1 ⟨win.2,true⟩ initial
  have step : out.1=reference := checked.1
  let words := NativeCappedFrameOwners.build view (NativeCutPatches.index tree)
  let adjust := fun x z => loc.ports.adjust ((addr).decode x) z
  let last := NativeSoftBodyLocalArchive.save plans words out.2.1.page (own) (roots).get j.root adjust awake numbers out.2.1.base slab.length out.2.2
  have goodPool : NativeSoftBodyLocalPool.Good (addr) (own) (roots).get (degree) (R).tickets j.root.val
      reference.1.store.machine.body out.2.1.base.current := by
    rw [exactRoot]
    exact checked.2.1
  have final_ := NativeSoftBodyLocalArchive.saved plans words out.2.1.page (addr) (own) (roots).get (degree) (R).tickets j.root
    adjust awake rfl numbers equalNumbers out.2.1.base slab.length out.2.2 book reference.1.store.machine.body opened goodPool checked.2.2.1 checked.2.2.2
  let state := NativeRetimeProjection.state fit out.1.1
  let rad := NativePhysicalReserveTable.reserve (fun a b => (quotes a b).leg) j.original.tree j.original.location.handle
  let task := NativePreparedQuotedLayout.task q p D cfg j pr.listed rad
  have price : key=task.quote book := by
    rw [show key=cached.quote book from IndexedRootForest.quoted_exact compare (roots) idx cached book valid]
    change ArchiveRoot.key j.original.location.ports (fun _ => pr.force) book=_
    rw [pr.force_eq]
    rfl
  have actual : state=NativePreparedQuotedRecords.run q p D cfg quotes j pr.listed book := by
    dsimp only [state]
    rw [step]
    dsimp only [reference,initial,win]
    rw [price,show program=NativePreparedQuotedService.compile q p D cfg quotes j pr.listed from pr.checked]
    rfl
  let e : E := ⟨j,pr.listed,book,state,actual,j.named ▸ enabled,good.1,good.2⟩
  have measured := NativeSoftBodyLocalRoot.counted (addr) (own) (roots).get (degree) slots loc family which orders ordered
    (fun _ _ => rfl) page fresh assigned narrow mono rooted writer pr.machine.source ordinal rank view inverse compare plans numbers (R).tickets
    subset pr.machine.table program pr.machine.consistent win.1 ⟨win.2,true⟩ initial awake.replay.retained.raw
    opened.raw (show NativeSoftBodyHomeCoverage.Past (addr) (own) (roots).get (R).tickets (loc.ports.root+1) awake.replay.retained.raw from
      by simpa only [through,exactRoot] using opened.past) opened.parked
  have nativeCount : out.2.2=NativePreparedQuotedProbeJournal.count q p D cfg routing e := by
    calc
      out.2.2 = _ := measured
      _ = NativePreparedQuotedProbeJournal.count q p D cfg routing e := by
        dsimp only [initial,win]
        rw [price,show program=NativePreparedQuotedService.compile q p D cfg quotes j pr.listed from pr.checked]
        rfl
  have next : (agrees) last e.after := by
    change NativeSoftBodyLocalArchive.Ready (addr) (own) (roots).get (degree) (R).tickets out.1.1.store.machine.body last
    rw [step]
    exact final_
  exact ⟨⟨e,last,rfl,rfl,e.segment.1,next,e.records.1.sound,e.effects.reads.1⟩,rfl,?_⟩
  let stopped := NativeSoftBodyLocalFinish.run (own) words out.2.1.page plans out.2.1.base awake.measured
  have total : stopped.ticketCells=cells q p D cfg j.root := by
    rw [show stopped.ticketCells=NativeSoftBodyLocalFinish.cells plans from
      NativeSoftBodyLocalFinish.counted (own) words out.2.1.page plans out.2.1.base awake.measured,sizes,built]
    <;> rfl
  change (⟨j.root.val,out.2.2,stopped.ticketCells⟩ : NativeSoftBodyLocalArchive.Sample)::saved.samples=
    ⟨j.root.val,NativePreparedQuotedProbeJournal.count q p D cfg routing e,cells q p D cfg j.root⟩::saved.samples
  rw [nativeCount,total]

def recordedRun (compare : DecidableLE ℝ) :
    {out : NativeSoftBodyRetainedAgenda.Outcome (spec_) (L).seeds (agrees) (L).jobs
      (GraphForest.initial (A:=H) (L).source) //
      out.carry.samples=(out.opened.map (receipt)).reverse} := by
  let book := GraphForest.initial (A:=H) (L).source
  let index := NativeArchiveIndex.empty D.count (extent)
  let directory := NativeSoftBodyPositions.prepare (addr) (bodies)
  let ranks := NativeSoftBodyGrowingPrepared.positions q p D cfg
  let raw := NativeSoftBodyFrontierTransaction.start (b:=(geometry q p).bodyCount) (addr) book
  let seeds := seedTable
  let store := NativeSoftBodyLocalArchive.fromRows seeds raw
  let jobs := NativeSoftBodyGrowingPrepared.jobs q p D cfg routing
  have sorted : NativeSoftBodyHomeOrdered.Ordered (spec_) jobs := by
    change List.Pairwise (fun a b : Pr => a.job.root.val<b.job.root.val) jobs
    have all : (jobs.map (fun pr : Pr => pr.job)).Pairwise (fun a b => a.root.val<b.root.val) := by
      rw [show jobs.map (·.job)=(L).jobs from NativeSoftBodyGrowingPrepared.listed_jobs q p D cfg routing]
      apply (NativePreparedQuotedLayout.registered_order q p D cfg).imp
      intro a b earlier
      simpa only [a.named,b.named] using earlier
    exact List.pairwise_map.mp all
  let out := NativeSoftBodyHomeOrdered.run (spec_) (L).seeds (agrees) (roots) (fun s : Saved => s.last)
    (fun s : Saved => s.samples) (receipt) compare
    (openRoot q p D cfg routing compare directory ranks rfl seeds rfl) jobs sorted book index store
    ⟨NativeArchiveIndex.empty_agrees _,fun _ h => by cases h⟩
    (NativeSoftBodyLocalArchive.start (addr) (own) (roots).get (degree) (R).tickets D.count book raw
      (NativeSoftBodyFrontierTransaction.initial (addr) (own) (roots).get (degree) book (fun _ => rfl)) ⟨rfl,rfl⟩)
    (fun _ h => by cases h)
    ⟨PhysicalBusiness.initial_sound _ _ _ (L).source rfl,(fun _ h => by cases h),(fun _ h => by cases h),(fun _ h => by cases h)⟩
    (fun _ _ => Nat.zero_le _)
  rw [←NativeSoftBodyGrowingPrepared.listed_jobs q p D cfg routing]
  exact ⟨out.1,by simpa only [show store.samples=[] from rfl,List.append_nil] using out.2⟩

def run (compare : DecidableLE ℝ) :
    NativeSoftBodyRetainedAgenda.Outcome (spec_) (L).seeds (agrees) (L).jobs
      (GraphForest.initial (A:=H) (L).source) :=
  (recordedRun q p D cfg routing compare).1

theorem matched_samples (compare : DecidableLE ℝ) :
    let out := run q p D cfg routing compare
    out.carry.samples=(out.opened.map (receipt)).reverse :=
  (recordedRun q p D cfg routing compare).2

theorem actual_probes (compare : DecidableLE ℝ) :
    let out := run q p D cfg routing compare
    out.carry.failed=(out.opened.map (NativePreparedQuotedProbeJournal.count q p D cfg routing)).sum := by
  let out := run q p D cfg routing compare
  have total := out.valid.probes.symm
  rw [show out.carry.samples=(out.opened.map (receipt)).reverse from matched_samples q p D cfg routing compare] at total
  simpa only [List.map_reverse,List.map_map,List.sum_reverse,Function.comp_def] using total

theorem projected (compare : DecidableLE ℝ) :
    let out := run q p D cfg routing compare
    let ref := NativePreparedQuotedAgenda.run q p D cfg routing compare
    out.opened=ref.opened ∧ out.book=ref.book := by
  let out := run q p D cfg routing compare
  let ref := NativePreparedQuotedAgenda.run q p D cfg routing compare
  apply NativeSoftBodyReplayProjection.unique (NativePreparedQuotedAgenda.spec q p D cfg routing) (L).seeds _ _
    (NativeSoftBodyReplayProjection.converted q p D cfg routing out.trace) ref.trace rfl rfl
  · intro e
    change GraphForest.rootEnabled (L).seeds e.before e.job.root.val=true
    simpa only [e.job.named] using e.active
  · exact NativeSoftBodyReplayProjection.entry q p D cfg routing

theorem seed_work (compare : DecidableLE ℝ) :
    let out := run q p D cfg routing compare
    out.carry.cursor.delivered≤2*(R).tickets.length ∧ out.carry.cursor.reads≤D.count ∧
      out.carry.replay.delivered≤out.carry.replay.index.visits := by
  let out := run q p D cfg routing compare
  have a := out.valid.charge
  have b := out.valid.shape
  have c := out.valid.replay.mass
  have d := out.valid.replay.charged
  exact ⟨by omega,by omega,by omega⟩

theorem actual_cells (compare : DecidableLE ℝ) :
    let out := run q p D cfg routing compare
    out.carry.numbers.writes=(out.opened.map (fun e => cells q p D cfg e.job.root)).sum := by
  let out := run q p D cfg routing compare
  have result := out.valid.cells.symm
  rw [show out.carry.samples=(out.opened.map (receipt)).reverse from matched_samples q p D cfg routing compare] at result
  simpa only [List.map_reverse,List.map_map,List.sum_reverse,Function.comp_def] using result

theorem no_row_scan (compare : DecidableLE ℝ) :
    (run q p D cfg routing compare).carry.rowReads=0 :=
  (run q p D cfg routing compare).valid.noRowScan

theorem failed_journal (compare : DecidableLE ℝ) :
    let out := run q p D cfg routing compare
    (out.carry.failedByRoot.map Prod.snd).sum=out.carry.failed ∧ out.carry.failedByRoot.length=out.carry.launched := by
  let out := run q p D cfg routing compare
  constructor
  · simpa only [NativeSoftBodyLocalArchive.State.failedByRoot,List.map_map,Function.comp_def] using out.valid.probes
  · simpa only [NativeSoftBodyLocalArchive.State.failedByRoot,List.length_map] using out.valid.launched

theorem matched_probes (compare : DecidableLE ℝ) :
    let out := run q p D cfg routing compare
    out.carry.failedByRoot=(out.opened.map (fun e => (e.job.root.val,NativePreparedQuotedProbeJournal.count q p D cfg routing e))).reverse := by
  let out := run q p D cfg routing compare
  unfold NativeSoftBodyLocalArchive.State.failedByRoot
  rw [show out.carry.samples=(out.opened.map (receipt)).reverse from matched_samples q p D cfg routing compare]
  simp only [List.map_reverse,List.map_map,Function.comp_def]

end UndirectedSSSP.NativeSoftBodyLocalAgenda
