import NativeObservedProbeGroup

/-! Every failed probe, at every depth of a normalized native
invocation, consumes a unit of the recursive geometric account.
The proof constructs each child's dynamic preconditions at its real
call and carries its live account through all intervening writes. -/
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeObservedProbeInduction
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

theorem run (k : Nat) {t} (p : Program G pts h k t) (scope : Range h) (name : Site t → Option A)
    (shape : Shape slots leaders k p name) (layout : Layout slots k p name) (matches_ : Matches k p scope)
    (win : Window) (base : ℝ) (reg : Registered base win.2) (norm : Normal k p win.1)
    (path : Path full t) (links : ∀x,loc.handle (path.embed x)=name x) (faith : NativeCappedRouteCuts.Faithful path)
    (mem : Saved k p) (s : State A T full h) (mask : Index h→Prop) (bank : Bank slots s mask)
    (fences : (data k p mem).Current scope mask) (span : win.2.hi.Admits win.2.lo)
    (req : Request slots leaders k p name shape base win.2 mem s.store.machine.finished)
    (floor : ∀a,Own name a→Above a win.2.lo s) (old : P s) (time : origin≤win.2.lo) :
    Settles slots leaders loc rows k p name shape win path mem s := by
  induction k generalizing t scope win base s mask with
  | zero =>
    let res := NativeCappedKernel.run slots leaders (visitor) 0 p win path mem s
    change (0:ℝ)+((res.2.map fun _ => (0:ℝ)).getD 0)≤0
    cases res.2 <;> norm_num
  | succ k ih => cases p with
    | inl p =>
      let res := NativeCappedKernel.run slots leaders (visitor) (k+1) (Sum.inl p : Program G pts h (k+1) t) win path mem s
      change (0:ℝ)+((res.2.map fun _ => (0:ℝ)).getD 0)≤0
      cases res.2 <;> norm_num
    | inr g =>
      obtain ⟨rfl,matching⟩ := matches_
      apply NativeObservedProbeGroup.group slots leaders loc rows P law origin reached g name shape path layout matching win base reg norm
        links faith mem s mask bank fences span req floor old time
      intro f i parent grid child live cm bank_ stock_ length_ input floor_ old_ time_
      apply ih (g.child i) _ _ (shape.2 i) (layout.2 i) (matching i) ⟨_,.localCell f⟩ parent grid (norm.2 i)
        (NativeColdTerminal.descend f (g.route i) path) _ (NativeCappedRouteCuts.descended f (g.route i) path faith)
        child live cm bank_ stock_ length_ input floor_ old_ time_
      intro x;rw [NativeCappedShape.embedded,links];rfl

end UndirectedSSSP.NativeObservedProbeInduction
