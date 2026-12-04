import NativeCappedGroupReturn

/-! Complete structural induction for the capped physical interpreter,
including warm resumes. The only external facts concern the stored
tree, directory and real addresses, and the concrete per-leaf business
transition. No service, cursor progress or child finishing premise is
supplied to the root theorem. -/

noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedExhaustion

open scoped NNReal
open NativeColdProgram (Program Saved Terminal Window fresh fee)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockMachine (Parent Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativeCappedShape (Shape Own Quiet embed)
open NativeCappedChildService (Request Answer)
open NativeCappedKernel (Visitor)
open NativeCappedVisitor (Law)
open NativePhysicalCalendar (Addressing)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}

variable (slots : Handles A h) (leaders : Array (Index h)) (visitor : Visitor A T full h) (real : Site full → Option A)
variable (law : Law real visitor)
include law

omit [DecidableEq A] in
private theorem terminal (p : Terminal t) (name : Site t → Option A) (struct_ : Quiet p name) (win : Window)
    (path : Path full t) (links : ∀x,real (path.embed x)=name x) (s : State A T full h) :
    let out := NativeCappedKernel.terminal visitor p win path s
    (out.2=none → ∀a,Own name a → out.1.store.machine.finished a=true) ∧
      ((NativeColdObservation.limit win.2).isSome → out.2=none) := by
  cases p with
  | quiet t => exact ⟨fun _ a home => (struct_ a home).elim,fun _ => rfl⟩
  | leaf b =>
    refine ⟨?_,fun hit => law.forced _ _ _ _ hit⟩
    rintro gone a ⟨x,hx⟩
    cases x
    exact law.retired _ _ _ (fee s 1) gone a ((links _).trans hx)

theorem run (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (shape : Shape slots leaders k p name)
    (win : Window) (path : Path full t) (links : ∀x,real (path.embed x)=name x) (old : Saved k p) (s : State A T full h)
    (window : win.2.lo≤win.2.hi.endpoint) (ready : Request slots leaders k p name shape win.2 old s.store.machine.finished) :
    Answer slots leaders k p name shape win.2 (NativeCappedKernel.run slots leaders visitor k p win path old s) := by
  induction k generalizing t win s with
  | zero =>
    obtain ⟨done_,force_⟩ := terminal visitor real law p name shape.down win path links s
    exact ⟨done_,fun _ _ => trivial,force_⟩
  | succ k ih =>
    cases p with
    | inl p =>
      obtain ⟨done_,force_⟩ := terminal visitor real law p name shape.down win path links s
      exact ⟨done_,fun _ _ => trivial,force_⟩
    | inr g =>
      apply NativeCappedGroupReturn.group slots leaders g name shape visitor real law win path links old s window ready
      intro f present i mem live input
      have command := NativeClockMachine.ordered g.width g.positive g.reserve win.2 old.cursor
        (fun _ => some (NativeCappedProgram.refresh g.range old.cursor old.first win.2.lo s).1)
      have span := (command.inside f present).2.2
      apply ih (g.child i) (name ∘ embed (g.route i)) (shape.2 i)
        ⟨some g.width,.localCell f⟩ (NativeColdTerminal.descend f (g.route i) path) _ mem live
        (NativeSchedule.accepted_le span) input
      intro x;rw [NativeCappedShape.embedded];exact links _

theorem root (p : Program G pts h k full) (shape : Shape slots leaders k p real) (lo hi : ℝ)
    (room : lo≤hi) (s : State A T full h) (unused : ∀a,Own real a → s.store.machine.finished a=false) :
    let result := NativeCappedKernel.begin slots leaders visitor p lo ⟨hi,true⟩ s
    result.2=none ∧ ∀a,Own real a → result.1.store.machine.finished a=true := by
  let win : Window := ⟨none,.root lo ⟨hi,true⟩⟩
  let path : Path full full := ⟨id,id⟩
  have schedule : NativeSchedule.Contains win.2.lo win.2.hi lo := ⟨le_rfl,by simpa [win,Parent.hi,NativeCuts.Cut.Admits] using room⟩
  have answer := run slots leaders visitor real law k p real shape win path (fun _ => rfl) (fresh k p lo) s room
    (.inl ⟨lo,rfl,schedule,unused⟩)
  have hit : (NativeColdObservation.limit win.2).isSome := by simp [win,NativeColdObservation.limit,room]
  exact ⟨answer.final hit,answer.done_ (answer.final hit)⟩

omit law in
theorem physical [DecidableEq T] {point : T → V} (loc : Addressing A T full) (rows : GraphRows G point)
    (p : Program G pts h k full) (shape : Shape slots leaders k p loc.handle) (lo hi : ℝ) (room : lo≤hi)
    (s : State A T full h) (unused : ∀a,Own loc.handle a → s.store.machine.finished a=false) :
    let result := NativeCappedProgram.begin slots leaders loc rows p lo ⟨hi,true⟩ s
    result.2=none ∧ ∀a,Own loc.handle a → result.1.store.machine.finished a=true := by
  have all := root slots leaders (NativeCappedKernel.callback slots loc rows) loc.handle (NativeCappedVisitor.physical slots loc rows)
    p shape lo hi room s unused
  rwa [NativeCappedKernel.root] at all

end UndirectedSSSP.NativeCappedExhaustion
