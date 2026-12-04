import NativeCappedGridService

/-! The complete physical recursion returns its measured grid cache at every pause. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeCappedGridExecution

open scoped NNReal
open NativeColdProgram (Group Program Saved Window Loop fee)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockMachine (Parent Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativeCappedShape (Shape Own embed)
open NativeSplitBlocks (Index)
open NativeCappedChildService (home dispatch)
open NativeCappedGridResidency (Request Kept Normal parked)
open NativeCappedNormalizedCursor (Registered)
open NativeCappedKernel (Visitor)
open NativeCappedVisitor (Law)
open OriginalOutput (Graph)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (visitor : Visitor A T full h) (real : Site full → Option A)
variable (law : Law real visitor)
include law
theorem kept (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (shape : Shape slots leaders k p name)
    (win : Window) (base : ℝ) (reg : Registered base win.2) (norm : Normal k p win.1)
    (path : Path full t) (links : ∀x,real (path.embed x)=name x) (cache : Saved k p) (s : State A T full h)
    (span : win.2.hi.Admits win.2.lo) (input : Request slots leaders k p name shape base win.2 cache s.store.machine.finished) :
    let out := NativeCappedKernel.run slots leaders visitor k p win path cache s
    ∀ret,out.2=some ret→Kept slots leaders k p name shape win.1 base win.2.hi.endpoint win.2.cap ret out.1.store.machine.finished := by
  induction k generalizing t win base s with
  | zero => intro _ _ _;trivial
  | succ k ih => cases p with
    | inl => intro _ _ _;trivial
    | inr g =>
      let latest := NativeCappedProgram.refresh g.range cache.cursor cache.first win.2.lo s
      let visit := NativeClockMachine.enter g.width g.positive g.reserve win.2 cache.cursor (fun _ => some latest.1)
      obtain ⟨o,stock,persist,regular⟩ := NativeCappedGridLaunch.prepared slots leaders g name shape win cache s base reg span norm input
      let start : Loop A T full h g.count (NativeCappedChildService.Memo g) :=
        ⟨fee s (1+latest.2+visit.tested+visit.setup+visit.probes),cache.opened,cache.items⟩
      let services := dispatch slots leaders g visitor path
      let after_ := NativeCappedProgram.frames slots leaders g.gaps g.directory services visit.frames start
      let track := fun b => parked slots leaders g name shape o.entry.origin b o.entry.cap
      have chain : NativeCappedContacts.Chain (max o.at_ win.2.lo) (min win.2.hi.endpoint o.entry.cap) (visit.frames.map Frame.slice) := by
        rw [congrArg (fun v : NativeClockMachine.Visit g.width => v.frames.map Frame.slice) o.chosen]
        exact NativeCappedContacts.advanced _ _ _ _ _ _ _ o.cursor o.fits
      have order := NativeClockMachine.ordered g.width g.positive g.reserve win.2 cache.cursor (fun _ => some latest.1)
      have laws (f) (mem : f∈visit.frames) : NativeCappedFrameChain.Laws (home g name) track services f := by
        dsimp only [track]
        rw [←(NativeCappedGroupWaiting.entered o f mem).1]
        apply NativeCappedGridService.laws slots leaders visitor real law g name shape o.entry.origin path links f (order.inside f mem).2.2
        intro i part live request
        apply ih (g.child i) _ (shape.2 i) ⟨_,.localCell f⟩ o.entry.origin (regular f mem) (norm.2 i) (NativeColdTerminal.descend f (g.route i) path)
          _ part live (order.inside f mem).2.2 request
        intro x;rw [NativeCappedShape.embedded,links];rfl
      have folded := NativeCappedFrameChain.frames shape.1.bands slots leaders g.gaps g.directory shape.1.places (home g name)
        shape.1.named track (fun b => NativeCappedGridResidency.localPark slots leaders g name shape o.entry.origin b o.entry.cap)
        services visit.frames _ _ chain laws start stock
      let result := NativeCappedKernel.run slots leaders visitor (k+1) (.inr g) win path cache s
      let saved : NativeColdProgram.Local h g.count (NativeCappedChildService.Memo g) := ⟨latest.1,visit.saved,after_.opened,after_.items⟩
      have memo : result.2=(if NativeColdProgram.retain visit.saved then some saved else none) := rfl
      have prior := NativeCappedExhaustion.run slots leaders visitor real law (k+1) (.inr g) name shape win path links cache s (NativeSchedule.accepted_le span)
        (NativeCappedGridResidency.plain slots leaders _ _ _ _ base win.2 _ _ input)
      intro _ ret back
      change result.2=some ret at back
      rcases NativeCappedPause.outcome o with ⟨spent,_⟩|⟨m,here,active,cap,resident,_⟩
      · rw [memo,spent] at back; contradiction
      · have yes : result.2=some saved := by rw [memo,active];rfl
        obtain rfl := Option.some.inj (back.symm.trans yes)
        have fixed := NativeCappedNormalizedCursor.fields o m here
        have stock_ := folded.1
        have time : win.2.hi.endpoint≤o.entry.cap := cap ▸ resident.current
        rw [min_eq_left time] at stock_
        refine ⟨prior.saved _ back,m,here,persist m here,?_⟩
        change NativeCappedCheckpoint.Stored _ _ (parked slots leaders g name shape m.origin win.2.hi.endpoint m.cap) _ _ _
        rw [fixed.2.1,fixed.2.2]
        exact stock_

end UndirectedSSSP.NativeCappedGridExecution
