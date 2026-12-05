import NativeSoftBodyTimelineReceipts
import NativeSoftBodyWarmGeometry
import NativeObservedProbeGroup
import NativeMixedForestBudget

/-! Saved grid origins and capped faces in the selected, recursive physical
call stream. The same child call records index the chronological event
producer and the native bank/clock entry guards. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyRegisteredCalls
open scoped NNReal
open NativeColdPhysical (State)
open NativeColdProgram (Program Saved Window)
open NativeColdOffers (Handles)
open NativeCappedShape (Shape Own embed)
open NativeCappedTemporalLayout (Layout)
open NativeCappedFenceCache (data nested)
open NativeCappedFenceSweep (Bank)
open NativeCappedChildService (home dispatch)
open NativeCappedGridResidency (Request Normal parked)
open NativeCappedNormalizedCursor (Registered Stored)
open NativeCappedFrontierFloor (Above)
open NativeCappedFrontierDispatch (Business)
open NativeCappedProgramRanges (Matches)
open NativeClockMachine (Parent Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativePhysicalCalendar (Addressing)
open NativeColdIntervals (Range)
open NativeSplitBlocks (Index)
open NativeCappedPause (Opening)
open MarkTree (Site)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {h : Nat} {full : MarkTree.Tree ℝ} {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I}
variable {pts : Anchors A V} {point : T→V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (rows : Site full→PhysicalBusiness.GraphRows G point)
local notation "visitor" => NativeObservedWaitingExecution.visitor slots loc rows

/-- All selected real calls receive an opening of their own saved clock.
The child frames use this same opening's grid and permanent ceiling. -/
def All : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) →
    Window → ℝ → Path full t → Saved k p → State A T full h → Prop
  | 0,_,_,_,_,_,_,_ => True
  | _+1,_,.inl _,_,_,_,_,_ => True
  | k+1,_,.inr g,win,base,path,mem,s =>
    let latest := NativeCappedProgram.refresh g.range mem.cursor mem.first win.2.lo s
    let visit := NativeClockMachine.enter g.width g.positive g.reserve win.2 mem.cursor (fun _ => some latest.1)
    let calls := NativeCappedCallTrace.frames g.directory slots leaders g.gaps (dispatch slots leaders g visitor path)
      visit.frames (NativeObservedGroupWaiting.initial g win mem s)
    (∀m,mem.cursor=some m → m.first≤win.2.lo) ∧
    ∃o : Opening g.width g.positive win.2 visit,
      (∀m,visit.saved=some m→Stored win.1 base g.width win.2.cap win.2.hi.endpoint m) ∧
      (∀f∈visit.frames,Registered o.entry.origin (.localCell f) ∧
        f.cap=o.entry.cap ∧ f.slice.rightCut.Admits f.slice.lower) ∧
      ∀e∈calls,e.2.index=e.2.memo.1 ∧ All k (g.child e.2.memo.1) ⟨_,.localCell e.1⟩ o.entry.origin
        (NativeColdTerminal.descend e.1 (g.route e.2.memo.1) path) e.2.memo.2 e.2.before

variable (P : State A T full h→Prop) (law : Business slots loc.handle loc.address (NativeObservedWaitingExecution.visitor slots loc rows) P)
include law in
theorem run (k : Nat) {t} (p : Program G pts h k t) (scope : Range h) (name : Site t → Option A)
    (shape : Shape slots leaders k p name) (layout : Layout slots k p name) (matches_ : Matches k p scope)
    (win : Window) (base : ℝ) (reg : Registered base win.2) (norm : Normal k p win.1)
    (path : Path full t) (links : ∀x,loc.handle (path.embed x)=name x) (faith : NativeCappedRouteCuts.Faithful path)
    (mem : Saved k p) (s : State A T full h) (mask : Index h→Prop) (bank : Bank slots s mask)
    (fences : (data k p mem).Current scope mask) (span : win.2.hi.Admits win.2.lo)
    (req : Request slots leaders k p name shape base win.2 mem s.store.machine.finished)
    (floor : ∀a,Own name a→Above a win.2.lo s) (old : P s) :
    All slots leaders loc rows k p win base path mem s := by
  induction k generalizing t scope win base s mask with
  | zero => trivial
  | succ k ih => cases p with
    | inl => trivial
    | inr g =>
      obtain ⟨rfl,matching⟩ := matches_
      let latest := NativeCappedProgram.refresh g.range mem.cursor mem.first win.2.lo s
      let visit := NativeClockMachine.enter g.width g.positive g.reserve win.2 mem.cursor (fun _ => some latest.1)
      let service := dispatch slots leaders g visitor path
      let need := nested g (fun i => data k (g.child i))
      let start := NativeObservedGroupWaiting.initial g win mem s
      have plain := NativeCappedGridResidency.plain slots leaders _ _ _ _ base win.2 _ _ req
      obtain ⟨o,stock,saved,registered⟩ := NativeCappedGridLaunch.prepared slots leaders g name shape win mem s base reg span norm req
      obtain ⟨other,_,higher⟩ := NativeCappedFrontierLaunch.prepared slots leaders g name shape win.2 mem s layout.1
        (NativeSchedule.accepted_le span) mask bank fences plain floor
      have aligned := NativeCappedOpeningAgreement.same o other
      have still : ∀a,Own name a→Above a (max o.at_ win.2.lo) s := by rw [aligned.2.2];exact higher
      let track := fun b => parked slots leaders g name shape o.entry.origin b o.entry.cap
      let goal (f : Frame g.width) (x : NativeCappedCallTrace.Call A T (NativeCappedChildService.Memo g) full h g.count) :=
        x.index=x.memo.1 ∧ All slots leaders loc rows k (g.child x.memo.1) ⟨_,.localCell f⟩ o.entry.origin
          (NativeColdTerminal.descend f (g.route x.memo.1) path) x.memo.2 x.before
      have order := NativeClockMachine.ordered g.width g.positive g.reserve win.2 mem.cursor (fun _ => some latest.1)
      have prior (m : NativeClockMachine.Memo) (hit : mem.cursor=some m) : m.first≤win.2.lo := by
        rcases req with ⟨z,rfl,_⟩|⟨_,other,found,stamp,_⟩
        · contradiction
        · obtain rfl := Option.some.inj (found.symm.trans hit)
          exact stamp.first
      refine ⟨prior,o,saved,fun f used => ⟨registered f used,(NativeObservedGroupWaiting.entered o f used).1,(order.inside f used).2.2⟩,?_⟩
      have laws (f) (used : f∈visit.frames) : NativeCappedFrontierFrame.Laws shape.1.bands slots leaders g.gaps g.directory f (home g name) need
          (track f.slice.lower) (track f.slice.rightCut.endpoint) (service f) P := by
        dsimp only [track];rw [←(NativeObservedGroupWaiting.entered o f used).1]
        exact NativeCappedGridGuards.laws slots leaders loc.handle loc.address visitor P law g name shape layout matching path links faith
          f o.entry.origin (order.inside f used).2.2 (registered f used) norm.2
      have issued (f) (used : f∈visit.frames) : NativeCappedListGuard.Issued slots g.directory f (home g name) need (track f.slice.lower) (service f) P (goal f) := by
        dsimp only [track];rw [←(NativeObservedGroupWaiting.entered o f used).1]
        apply NativeCappedGridGuards.issued slots leaders visitor P g name shape matching path f o.entry.origin (goal f)
        intro i child live cm bank_ stock_ input floor_ old_
        refine ⟨rfl,?_⟩
        apply ih (g.child i) _ _ (shape.2 i) (layout.2 i) (matching i) ⟨_,.localCell f⟩ o.entry.origin
          (registered f used) (norm.2 i) (NativeColdTerminal.descend f (g.route i) path) _
          (NativeCappedRouteCuts.descended f (g.route i) path faith) child live cm bank_ stock_ (order.inside f used).2.2 input floor_ old_
        intro x;rw [NativeCappedShape.embedded,links];rfl
      exact NativeCappedFramesGuard.frames shape.1.bands slots leaders g.gaps g.directory (home g name) need track service P
        (NativeCappedFrontierExecution.free slots loc.handle loc.address visitor P law) goal visit.frames _ _ (NativeCappedOpeningAgreement.chain o) laws issued
        start mask bank ((NativeCappedFenceCache.flattened ..).mp fences) stock (fun i a ⟨x,here⟩ => still a ⟨embed (g.route i) x,here⟩)
        (NativeCappedFrontierExecution.free slots loc.handle loc.address visitor P law s _ old)

namespace Mixed
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest capacity Handle)
open NativeColdProgram (fresh)
open NativeColdPhysical (physical)
open NativeCappedTimelyReceipt (History)
open NativeSoftBodyMemory (bank owner)
open NativeCappedRecursiveCredit (budget balance)
open NativeCappedCallDebit (pending)
open ClosedPhysicalRoot (Book)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
variable (offers : List (NativeRetimeMixedService.Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical))
  (NativeCappedMemory.anchors q p D)))
variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)
  (listed : j∈(NativeMemoryRegistration.raw q p D δ ε slot).jobs)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "quoted" => NativeRetimeMixedService.quotes q p D δ ε slot offers j
local notation "loc" => NativeQuotedMemoryService.location q p D δ ε slot quoted j listed
local notation "code" => NativeQuotedMemoryService.compile q p D δ ε slot quoted j listed
local notation "job" => NativeQuotedRootCalendar.job q p D δ ε slot quoted j listed
local notation "slots" => NativeColdMount.slots q p D δ ε slot j listed
local notation "rows" => NativeCopiedReceipts.compiled (L)
local notation "family" => NativeSoftBodyBusiness.atSite (loc) (rows) (bank q p D δ ε slot) (owner (NativeRoles.table (geometry q p)))


theorem actual (before : Book H H) :
    All (slots) (code).leaders (loc) (family) (code).depth (code).program
      ⟨none,.root ((job).opening before) ((job).cap before)⟩ ((job).opening before) ⟨id,id⟩
      (fresh (code).depth (code).program ((job).opening before)) (NativeColdPhysical.mount (slots) ((job).initial before)) := by
  let dist := NativeRetimeMixedService.metric q p D δ ε slot offers j
  have triangle : ∀a b c,dist a c≤dist a b+dist b c := NativeRetimeMixedService.triangle _ _
  have agrees := NativeRetimeMixedService.agrees q p D δ ε slot offers j listed
  have normal := NativeQuotedMemoryService.normalized_at q p D δ ε slot (quoted) j listed dist triangle agrees
  let start : NativeColdPhysical.State H H (NativeQuotedMemoryService.tree q p D δ ε slot quoted j listed) (NativeColdLeaves.width j.original.tree) :=
    NativeColdPhysical.mount (slots) (NativePhysicalCalendar.initial before ((job).quote before) ((job).opening before))
  let visit := NativeObservedWaitingExecution.visitor (slots) (loc) (family)
  let P_ := fun (s : NativeColdPhysical.State H H (NativeQuotedMemoryService.tree q p D δ ε slot quoted j listed) (NativeColdLeaves.width j.original.tree)) => History (loc) ((job).opening before) (physical s)
  have inj : Function.Injective (fun a => ((loc).ports.template a).address) := by
    intro a b eq
    change (j.original.location.ports.template a).address=(j.original.location.ports.template b).address at eq
    rw [(L).templates j listed a,(L).templates j listed b] at eq
    exact NativeCopiedRows.Copy.index_injective (Fin.ext eq)
  have law : NativeCappedFrontierDispatch.Business (slots) (loc).handle (loc).address visit P_ :=
    NativeSoftBodyBusiness.business (slots) (loc) (rows) (bank q p D δ ε slot) (owner (NativeRoles.table (geometry q p)))
      ((job).opening before) (NativeCappedStart.registered q p D δ ε slot j listed) inj (NativeQuotedRootCalendar.inverse q p D δ ε slot quoted j listed)
  obtain ⟨shape⟩ := NativeQuotedRootRecords.shaped q p D δ ε slot quoted j listed
  obtain ⟨layout,matches_⟩ := NativeQuotedRootCalendar.ranges q p D δ ε slot quoted j listed
  obtain ⟨a,member⟩ := ArchiveRoot.occupied (job).handles
  have bounds := ArchiveRoot.inside (job).handles ((job).quote before) a member
  have inside : NativeSchedule.Contains ((job).opening before) ((job).cap before) ((job).opening before) := ⟨le_rfl,bounds.1.trans bounds.2⟩
  have first := NativeColdPhysical.first (slots) ((job).initial before)
  have fences := NativeCappedFenceCache.initial (code).depth (code).program (NativeColdBuild.full _) matches_
    ((job).opening before) (NativeCappedRoots.whole _)
  have initial : P_ start := ⟨NativeCappedOfferBook.initial (job) before,(fun _ no => by cases no),(fun _ no => by cases no)⟩
  exact run (slots) (code).leaders (loc) (family) P_ law (code).depth (code).program (NativeColdBuild.full _) (loc).handle shape layout matches_
    ⟨none,.root ((job).opening before) ((job).cap before)⟩ ((job).opening before)
    (show NativeCappedNormalizedCursor.Registered ((job).opening before) (.root ((job).opening before) ((job).cap before)) from le_rfl)
    normal ⟨id,id⟩ (fun _ => rfl) (fun _ _ => rfl) (fresh (code).depth (code).program ((job).opening before)) start
    (fun _ => False) first.2 fences inside.2 (.inl ⟨_,rfl,inside,fun _ _ => rfl⟩)
    (fun a ⟨x,named⟩ _ => ((job).initial_key_inside before x a named).1) initial

end Mixed
end UndirectedSSSP.NativeSoftBodyRegisteredCalls
