import NativeCappedReceiptExecution
import NativeActivePropagation
import NativeEntryRelease
import NativeCappedMemoryChronology

/-! Lift single-callback invariants of the physical sample archive and
book through recursive cached frames, including forced capped restarts. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedArchiveInvariant
open scoped NNReal
open NativeColdPhysical (State physical)
open NativeClockPhysical (Path)
open NativeColdProgram (Terminal Program Window Saved Loop)
open NativeColdOffers (Handles)
open NativeColdPivot (Directory)
open NativeColdOrder (Service)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativePhysicalCalendar (Addressing)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I M : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {point : T → V} {pts : Anchors A V}
variable {full : MarkTree.Tree ℝ} {h : Nat}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (rows : PhysicalBusiness.GraphRows G point)

variable (P : ClosedPhysicalRoot.Book A T → List (NativePhysicalCalendar.Sample A T full) → Prop)
local notation "valid" => fun (s : State A T full h) => P s.store.machine.body s.samples
variable (commit : ∀site a cuts f (s : NativePhysicalCalendar.State A T full), P s.book s.samples →
  let o := NativePhysicalCalendar.act loc rows site a cuts f s
  P o.book o.samples)

omit [DecidableEq A] [DecidableEq T] in
theorem shrink {a b : State A T full h} (drop : NativeCappedKeyDrops.Drops a b) (old : valid a) : valid b := by
  change P b.store.machine.body b.samples
  rwa [drop.samples,drop.book]

include commit in
theorem leaf (s : State A T full h) (x : MarkTree.Site full) (p : NativeClockMachine.Parent tag)
    (cuts : MarkTree.Site full → NativeCuts.Cut ℝ) (old : valid s) :
    valid (NativeColdObservation.visit slots loc rows x p cuts s).1 := by
  unfold NativeColdObservation.visit
  cases name : loc.handle x with
  | none => exact old
  | some a =>
    dsimp only
    cases used : s.store.machine.finished a with
    | true => exact old
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      cases chosen : NativeColdObservation.selected p (s.store.machine.key a) with
      | none => exact old
      | some z =>
        let f := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
        change P (physical (NativeColdPhysical.callback slots loc rows x a cuts f s)).book
          (physical (NativeColdPhysical.callback slots loc rows x a cuts f s)).samples
        rw [NativeCappedKeyDrops.callback]
        exact commit x a cuts f (physical s) old

include commit in
theorem terminal (p : Terminal t) (win : Window) (path : Path full t) (s : State A T full h) (old : valid s) :
    valid (NativeCappedProgram.terminal slots loc rows p win path s).1 := by
  cases p with
  | quiet => exact old
  | leaf => exact leaf slots loc rows P commit _ _ _ _ old

omit [DecidableEq T] in
theorem frames (gaps : Children G pts m) (d : Directory h m) (services : (f : Frame w) → Service A T full h m M)
    (law : ∀f,NativeColdPreserve.Visits valid (services f)) (fs : List (Frame w)) (s : Loop A T full h m M) (old : valid s.physical) :
    valid (NativeCappedProgram.frames slots leaders gaps d services fs s).physical := by
  induction fs generalizing s with
  | nil => exact old
  | cons f fs ih =>
    apply ih
    exact NativeCappedSweep.preserved (NativeColdForce.step slots leaders gaps d f) d (services f) valid
      (fun r tags state prior => shrink P (NativeCappedKeyDrops.step slots gaps d f leaders r tags state) prior)
      (law f) s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ old

include commit in
theorem run (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path full t)
    (mem : Saved k p) (s : State A T full h) (old : valid s) : valid (NativeCappedProgram.run slots leaders loc rows k p win path mem s).1 := by
  induction k generalizing t win s with
  | zero => exact terminal slots loc rows P commit p win path s old
  | succ k ih =>
    cases p with
    | inl p => exact terminal slots loc rows P commit p win path s old
    | inr g =>
      rw [NativeCappedProgram.run]
      apply frames slots leaders P
      · intro f i mem state prior;exact ih _ _ _ _ _ prior
      · exact old


end UndirectedSSSP.NativeCappedArchiveInvariant
