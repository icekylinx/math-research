import NativeObservedWaitingVisit
import NativeCappedGridGuards
import NativeCappedOpeningAgreement
import NativeObservedProbeAccount

/-! Every failed probe, at every depth of a normalized native
invocation, consumes a unit of the recursive geometric account.
The proof constructs each child's dynamic preconditions at its real
call and carries its live account through all intervening writes. -/
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeObservedProbeGroup
open scoped NNReal
open NativeColdPhysical (State)
open NativeColdProgram (Program Saved Window fee)
open NativeColdOffers (Handles)
open NativeCappedShape (Shape Own embed)
open NativeCappedTemporalLayout (Layout)
open NativeCappedFenceCache (data nested)
open NativeCappedFenceSweep (Bank)
open NativeCappedChildService (home dispatch)
open NativeCappedGridResidency (Request Normal parked)
open NativeCappedNormalizedCursor (Registered)
open NativeCappedFrontierFloor (Above)
open NativeCappedFrontierDispatch (Business)
open NativeCappedProgramRanges (Matches)
open NativeClockMachine (Parent Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativePhysicalCalendar (Addressing)
open NativeColdIntervals (Range)
open NativeSplitBlocks (Index)
open NativeObservedProbeAccount (Settles)
open MarkTree (Site)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {h : Nat} {full : MarkTree.Tree ℝ} {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I}
variable {pts : Anchors A V} {point : T→V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (rows : MarkTree.Site full→PhysicalBusiness.GraphRows G point)
local notation "visitor" => NativeObservedWaitingExecution.visitor slots loc rows
variable (P : State A T full h→Prop) (law : Business slots loc.handle loc.address (NativeObservedWaitingExecution.visitor slots loc rows) P)
variable (origin : ℝ) (reached : ∀s,P s→∀a,s.store.machine.reached a≤origin)
include law reached

variable {k : Nat} {t : MarkTree.Tree ℝ}
variable (g : NativeColdProgram.Group G pts h (Program G pts h k) t)
variable (name : Site t→Option A) (shape : Shape slots leaders (k+1) (.inr g) name) (path : Path full t)
def Children := ∀(f : Frame g.width) (i : Fin (g.count+1)) (base : ℝ),Registered base (Parent.localCell f) →
  ∀(mem : Saved k (g.child i)) (s : State A T full h) (mask : Index h→Prop),Bank slots s mask →
  (data k (g.child i) mem).Current (g.directory.bounds.get i) mask → f.slice.rightCut.Admits f.slice.lower →
  Request slots leaders k (g.child i) (name ∘ embed (g.route i)) (shape.2 i) base (Parent.localCell f) mem s.store.machine.finished →
  (∀a,home g name i a→Above a f.slice.lower s) → P s → origin≤f.slice.lower →
  Settles slots leaders loc rows k (g.child i) (name ∘ embed (g.route i)) (shape.2 i)
    ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (g.route i) path) mem s

theorem group (layout : Layout slots (k+1) (.inr g) name) (matching : ∀i,Matches k (g.child i) (g.directory.bounds.get i))
    (win : Window) (base : ℝ) (reg : Registered base win.2) (norm : Normal (k+1) (.inr g) win.1)
    (links : ∀x,loc.handle (path.embed x)=name x) (faith : NativeCappedRouteCuts.Faithful path)
    (mem : Saved (k+1) (.inr g)) (s : State A T full h) (mask : Index h→Prop) (bank : Bank slots s mask)
    (fences : (data (k+1) (.inr g) mem).Current g.range mask) (span : win.2.hi.Admits win.2.lo)
    (req : Request slots leaders (k+1) (.inr g) name shape base win.2 mem s.store.machine.finished)
    (floor : ∀a,Own name a→Above a win.2.lo s) (old : P s) (time : origin≤win.2.lo)
    (kids : Children slots leaders loc rows P origin g name shape path) :
    Settles slots leaders loc rows (k+1) (.inr g) name shape win path mem s := by
  let latest := NativeCappedProgram.refresh g.range mem.cursor mem.first win.2.lo s
  let visit := NativeClockMachine.enter g.width g.positive g.reserve win.2 mem.cursor (fun _ => some latest.1)
  let service := dispatch slots leaders g (visitor) path
  let need := nested g (fun i => data k (g.child i))
  let start := NativeObservedGroupWaiting.initial g win mem s
  have plain := NativeCappedGridResidency.plain slots leaders _ _ _ _ base win.2 _ _ req
  obtain ⟨o,stock,_,registered⟩ := NativeCappedGridLaunch.prepared slots leaders g name shape win mem s base reg span norm req
  obtain ⟨other,_,higher⟩ := NativeCappedFrontierLaunch.prepared slots leaders g name shape win.2 mem s layout.1 (NativeSchedule.accepted_le span) mask bank fences plain floor
  have aligned := NativeCappedOpeningAgreement.same o other
  have still : ∀a,Own name a→Above a (max o.at_ win.2.lo) s := by rw [aligned.2.2];exact higher
  have cache : ∀m,mem.cursor=some m→NativeCappedNormalizedCursor.Stored win.1 base g.width win.2.cap win.2.lo m := by
    intro m stored
    rcases req with ⟨price,rfl,_,_⟩|⟨_,m',found,pre,_⟩
    · contradiction
    · obtain rfl := Option.some.inj (stored.symm.trans found); exact pre
  have local_ := NativeObservedWaitingVisit.debit slots leaders loc rows g name win path mem s shape layout matching links faith P law mask bank fences old
    (fun a => (reached s old a).trans time) plain floor span base reg norm.1 cache
  apply NativeObservedProbeAccount.node slots leaders loc rows g name shape win path mem s (by rw [o.chosen];exact ⟨_,rfl⟩) local_.1
  let track := fun b => parked slots leaders g name shape o.entry.origin b o.entry.cap
  let goal := fun f => NativeCappedCallDebit.Paid (NativeObservedProbeAccount.value slots leaders g name shape)
    (NativeObservedProbeAccount.cost slots leaders loc rows g path f) (service f)
  have order := NativeClockMachine.ordered g.width g.positive g.reserve win.2 mem.cursor (fun _ => some latest.1)
  have laws (f) (used : f∈visit.frames) : NativeCappedFrontierFrame.Laws shape.1.bands slots leaders g.gaps g.directory f (home g name) need
      (track f.slice.lower) (track f.slice.rightCut.endpoint) (service f) P := by
    dsimp only [track];rw [←(NativeObservedGroupWaiting.entered o f used).1]
    exact NativeCappedGridGuards.laws slots leaders loc.handle loc.address (visitor) P law g name shape layout matching path links faith
      f o.entry.origin (order.inside f used).2.2 (registered f used) norm.2
  have issued (f) (used : f∈visit.frames) : NativeCappedListGuard.Issued slots g.directory f (home g name) need (track f.slice.lower) (service f) P (goal f) := by
    dsimp only [track];rw [←(NativeObservedGroupWaiting.entered o f used).1]
    apply NativeCappedGridGuards.issued slots leaders (visitor) P g name shape matching path f o.entry.origin (goal f)
    intro i child live cm bank_ stock_ input floor_ old_
    apply NativeObservedProbeAccount.child slots leaders loc rows g name shape path f ⟨i,⟨i,child⟩,live⟩
    exact kids f i o.entry.origin (registered f used) child live cm bank_ stock_ (order.inside f used).2.2 input floor_ old_ (time.trans (order.inside f used).1)
  have licensed := NativeCappedFramesGuard.frames shape.1.bands slots leaders g.gaps g.directory (home g name) need track service P
    (NativeCappedFrontierExecution.free slots loc.handle loc.address (visitor) P law) goal visit.frames _ _ (NativeCappedOpeningAgreement.chain o) laws issued
    start mask bank ((NativeCappedFenceCache.flattened ..).mp fences) stock (fun i a ⟨x,here⟩ => still a ⟨embed (g.route i) x,here⟩)
    (NativeCappedFrontierExecution.free slots loc.handle loc.address (visitor) P law s _ old)
  exact licensed

end UndirectedSSSP.NativeObservedProbeGroup
