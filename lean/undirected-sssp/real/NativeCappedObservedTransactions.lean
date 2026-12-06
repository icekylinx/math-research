import NativeSoftBodyBusiness
import NativeCappedBookExecution

/-! An observer-dependent passive graph still runs the same physical
calendar. Its history is generated only by the callback at the named
actual site. This lemma transports book, sample, and retirement
invariants without enumerating or charging other bodies. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedObservedTransactions
open scoped NNReal
open NativeColdProgram (Terminal Program Saved Window Loop fee)
open NativeColdOffers (Handles)
open NativeColdPhysical (State physical)
open NativeClockGaps (Anchors)
open NativeClockMachine (Frame)
open NativeClockPhysical (Path)
open NativeColdOrder (Service)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing Sample)
open NativeCappedKernel (Visitor)
open MarkTree (Site)
open ClosedPhysicalRoot (Book)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I M : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (rows : Site full→PhysicalBusiness.GraphRows G point)
variable (P : Book A T → List (Sample A T full) → (A→Bool) → Prop)
def holds (s : State A T full h) := P s.store.machine.body s.samples s.store.machine.finished
def visit : Visitor A T full h := fun x => NativeCappedKernel.callback slots loc (rows x) x

def Commits := ∀(x : Site full) (a : A), loc.handle x=some a → ∀ cuts (z : ℝ) (s : NativePhysicalCalendar.State A T full),
  s.machine.finished a=false → P s.book s.samples s.machine.finished →
  let f := ClosedPhysicalRoot.event loc.ports a z s.book.next
  let next := NativePhysicalCalendar.act loc (rows x) x a cuts f s
  P next.book next.samples next.machine.finished

variable (commits : Commits loc rows P)
include commits in
theorem leaf (x : Site full) (w : NativeClockMachine.Parent tag) (cuts : Site full→NativeCuts.Cut ℝ) (s : State A T full h)
    (prior : holds P s) : holds P (visit slots loc rows x w cuts s).1 := by
  unfold visit NativeCappedKernel.callback NativeColdObservation.visit
  cases named : loc.handle x with
  | none => exact prior
  | some a =>
    dsimp only
    cases used : s.store.machine.finished a with
    | true => exact prior
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      cases accepted : NativeColdObservation.selected w (s.store.machine.key a) with
      | none => exact prior
      | some z =>
        let f := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
        let got := physical (NativeColdPhysical.callback slots loc (rows x) x a cuts f s)
        change P got.book got.samples got.machine.finished
        dsimp only [got]
        rw [NativeCappedKeyDrops.callback]
        exact commits x a named cuts z (physical s) used prior

omit [DecidableEq T] in
theorem frames (c : NativeGapRelease.Children G pts m) (d : NativeColdPivot.Directory h m)
    (services : (f : Frame w)→Service A T full h m M) (child : ∀f,NativeColdPreserve.Visits (holds P) (services f))
    (fs : List (Frame w)) (s : Loop A T full h m M) (initial : holds P s.physical) :
    holds P (NativeCappedProgram.frames slots leaders c d services fs s).physical := by
  induction fs generalizing s with
  | nil => exact initial
  | cons f fs ih =>
    apply ih
    apply NativeCappedSweep.preserved (NativeColdForce.step slots leaders c d f) d (services f) (holds P) _ (child f)
      s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ initial
    intro r tags s old
    have silent := NativeCappedKeyDrops.step slots c d f leaders r tags s
    have untouched := (NativeCappedMarks.actual slots c d f leaders r tags s).1
    simpa only [holds,silent.book,silent.samples,untouched] using old

include commits in
theorem run (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path full t) (mem : Saved k p)
    (s : State A T full h) (initial : holds P s) :
    holds P (NativeCappedKernel.run slots leaders (visit slots loc rows) k p win path mem s).1 := by
  have terminal {t} (t_ : Terminal t) (win : Window) (path : Path full t) (s : State A T full h) (old : holds P s) :
      holds P (NativeCappedKernel.terminal (visit slots loc rows) t_ win path s).1 := by
    cases t_ with
    | quiet => exact old
    | leaf b => exact leaf slots loc rows P commits _ _ _ (fee s 1) old
  induction k generalizing t win s with
  | zero => exact terminal p win path s initial
  | succ k ih => cases p with
    | inl t_ => exact terminal t_ win path s initial
    | inr g =>
      apply frames slots leaders P g.gaps g.directory _ _ _ _ initial
      intro f i memo live old
      exact ih (g.child memo.1) ⟨_,.localCell f⟩ _ memo.2 live old

end UndirectedSSSP.NativeCappedObservedTransactions
