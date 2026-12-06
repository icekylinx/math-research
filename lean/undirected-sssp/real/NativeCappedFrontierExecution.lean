import NativeCappedFrontierDispatch

/-! Every ordinary and cap-forced recursive visit consumes pending
keys above its actual starting boundary, advances any unfinished keys
to its actual upper endpoint, and carries the terminal history through
the literal interpreter. Fresh and saved invocations use the same law. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2300000
namespace UndirectedSSSP.NativeCappedFrontierExecution

open scoped NNReal
open NativeColdProgram (Program Saved Window Terminal fee fresh)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockMachine (Parent Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativeCappedShape (Shape Own Quiet embed)
open NativeCappedTemporalLayout (Layout)
open NativeCappedFenceCache (data nested)
open NativeCappedFenceSweep (Bank)
open NativeCappedProgramRanges (Matches)
open NativeCappedChildService (Request home parked dispatch)
open NativeCappedFrontierFloor (Above)
open NativeCappedKernel (Visitor)
open NativeCappedFrontierDispatch (Business)
open NativeColdIntervals (Range)
open NativeSplitBlocks (Index)
open MarkTree (Site)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {full : MarkTree.Tree ℝ} {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (real : Site full → Option A) (addr : A → Site full)
variable (visitor : Visitor A T full h) (P : State A T full h → Prop) (law : Business slots real addr visitor P)
include law

omit [DecidableEq A] in
theorem free (s : State A T full h) (n : Nat) (old : P s) : P (fee s n) :=
  law.admin (s:=s) (t:=fee s n) ⟨rfl,rfl,rfl,fun _ => le_rfl⟩ old

theorem terminal (t_ : Terminal t) (name : Site t → Option A) (quiet : Quiet t_ name) (win : Window)
    (path : Path full t) (links : ∀x,real (path.embed x)=name x) (s : State A T full h)
    (clock : ∀a,Own name a → Above a win.2.lo s) (old : P s) :
    let out := (NativeCappedKernel.terminal visitor t_ win path s).1
    P out ∧ ∀a,Own name a → Above a win.2.hi.endpoint out := by
  cases t_ with
  | quiet => exact ⟨old,fun a here => (quiet a here).elim⟩
  | leaf b =>
    have visited := law.leaf (path.embed (.vertex b)) win.2 (path.lift fun _ => win.2.hi) (fee s 1)
      (free slots real addr visitor P law s 1 old) (fun a here => clock a ⟨_,(links _).symm.trans here⟩)
    refine ⟨visited.1,?_⟩
    rintro a ⟨x,hx⟩;cases x;exact visited.2 a ((links _).trans hx)

theorem run (k : Nat) {t} (p : Program G pts h k t) (scope : Range h) (name : Site t → Option A)
    (shape : Shape slots leaders k p name) (layout : Layout slots k p name) (fits : Matches k p scope)
    (win : Window) (path : Path full t) (links : ∀x,real (path.embed x)=name x) (faith : NativeCappedRouteCuts.Faithful path)
    (mem : Saved k p) (s : State A T full h) (mask : Index h → Prop) (bank : Bank slots s mask)
    (fences : (data k p mem).Current scope mask) (inside : win.2.lo≤win.2.hi.endpoint)
    (ready : Request slots leaders k p name shape win.2 mem s.store.machine.finished) (clock : ∀a,Own name a → Above a win.2.lo s)
    (old : P s) :
    let out := (NativeCappedKernel.run slots leaders visitor k p win path mem s).1
    P out ∧ ∀a,Own name a → Above a win.2.hi.endpoint out := by
  induction k generalizing t scope win s mask with
  | zero => exact terminal slots real addr visitor P law p name shape.down win path links s clock old
  | succ k ih =>
    cases p with
    | inl p => exact terminal slots real addr visitor P law p name shape.down win path links s clock old
    | inr g =>
      obtain ⟨rfl,matching⟩ := fits
      let latest := NativeCappedProgram.refresh g.range mem.cursor mem.first win.2.lo s
      let visit := NativeClockMachine.enter g.width g.positive g.reserve win.2 mem.cursor (fun _ => some latest.1)
      let services := dispatch slots leaders g visitor path
      let need := nested g (fun i => data k (g.child i))
      let start := fee s (1+latest.2+visit.tested+visit.setup+visit.probes)
      let initial : NativeColdProgram.Loop A T full h g.count (NativeCappedChildService.Memo g) := ⟨start,mem.opened,mem.items⟩
      let out := NativeCappedKernel.run slots leaders visitor (k+1) (.inr g) win path mem s
      obtain ⟨o,stock,floor⟩ := NativeCappedFrontierLaunch.prepared slots leaders g name shape win.2 mem s layout.1 inside mask bank fences ready clock
      have chain : NativeCappedContacts.Chain (max o.at_ win.2.lo) (min win.2.hi.endpoint o.entry.cap) (visit.frames.map Frame.slice) := by
        rw [congrArg (fun v : NativeClockMachine.Visit g.width => v.frames.map Frame.slice) o.chosen]
        exact NativeCappedContacts.advanced _ _ _ _ _ _ _ o.cursor o.fits
      let parked_ := fun bound => parked slots leaders g name shape bound o.entry.cap
      have command := NativeClockMachine.ordered g.width g.positive g.reserve win.2 mem.cursor (fun _ => some latest.1)
      have laws (f : Frame g.width) (at_ : f∈visit.frames) : NativeCappedFrontierFrame.Laws shape.1.bands slots leaders g.gaps g.directory f
          (home g name) need (parked_ f.slice.lower) (parked_ f.slice.rightCut.endpoint) (services f) P := by
        have cap : f.cap=o.entry.cap := by dsimp only [visit,latest] at at_;rw [o.chosen] at at_;obtain ⟨_,_,rfl⟩ := List.mem_map.mp at_;rfl
        dsimp only [parked_];rw [←cap]
        have region := NativeSchedule.accepted_le (command.inside f at_).2.2
        apply NativeCappedFrontierDispatch.compiled slots leaders real addr visitor P law g name shape layout matching path links faith f region
        intro i child state cm valid leased request lower log
        apply ih (g.child i) (g.directory.bounds.get i) (name ∘ embed (g.route i)) (shape.2 i) (layout.2 i) (matching i)
          ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (g.route i) path) _ (NativeCappedRouteCuts.descended f (g.route i) path faith)
          child state cm valid leased region request lower log
        intro x;rw [NativeCappedShape.embedded,links];rfl
      have saved := (NativeCappedFenceCache.flattened g.directory need g.range mem.items mask).mp fences
      obtain ⟨advanced,log⟩ := NativeCappedFrontierFrames.frames shape.1.bands slots leaders g.gaps g.directory (home g name) need parked_ services P
        (free slots real addr visitor P law) visit.frames _ _ chain laws initial mask bank saved stock
        (fun i a ⟨x,here⟩ => floor a ⟨embed (g.route i) x,here⟩) (free slots real addr visitor P law s _ old)
      refine ⟨log,?_⟩
      by_cases full_ : win.2.hi.endpoint≤o.entry.cap
      · rw [min_eq_left full_] at advanced
        intro a owns;obtain ⟨i,in_⟩ := shape.1.covered a owns;exact advanced i a in_
      · obtain ⟨spent,_⟩|⟨_,_,_,cap,pending,_⟩ := NativeCappedPause.outcome o
        · have none_ : out.2=none := by
            change (if NativeColdProgram.retain visit.saved then some _ else none)=none
            rw [spent];rfl
          have finished := (NativeCappedExhaustion.run slots leaders visitor real law.roster (k+1) (.inr g) name shape win path links mem s inside ready).done_ none_
          intro a there still
          rw [finished a there] at still;contradiction
        · exact (full_ (cap ▸ pending.current)).elim

end UndirectedSSSP.NativeCappedFrontierExecution
