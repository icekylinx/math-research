import NativeCappedProgram
import NativeColdForceLaw
import NativeColdMount

/-! The cap-exhausting recursive evaluator retains graph soundness,
truthful per-sample cut maps, exact serials, unique physical callbacks
and synchronized blocked minima for each actual typed root job. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedValidity

open scoped NNReal
open NativeColdProgram (Program Local Saved Loop Window)
open NativeColdOffers (Handles)
open NativeColdPhysical (State physical)
open NativeColdValidity (Live)
open NativeClockMachine (Frame)
open NativeClockPhysical (Path)
open NativeColdOrder (Service)
open NativeColdPivot (Directory)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows Sound)
open NativeCuts (Cut)
variable {A T V I M : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {point : T → V} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T g) (rows : GraphRows G point)
variable (src : V) (base : Nat)

theorem terminal (p : NativeColdProgram.Terminal t) (win : Window) (path : Path g t) (s : State A T g h)
    (old : Live slots loc rows src base s) :
    Live slots loc rows src base (NativeCappedProgram.terminal slots loc rows p win path s).1 := by
  cases p with
  | quiet => exact old
  | leaf b =>
    exact NativeColdObservation.measured slots loc rows _ _ _ _ src base
      (NativeColdValidity.charged slots loc rows src base s 1 old)

theorem frames (c : Children G pts m) (d : Directory h m) (services : (f : Frame w) → Service A T g h m M)
    (law : ∀f,NativeColdPreserve.Visits (Live slots loc rows src base) (services f))
    (fs : List (Frame w)) (s : Loop A T g h m M) (old : Live slots loc rows src base s.physical) :
    Live slots loc rows src base (NativeCappedProgram.frames slots leaders c d services fs s).physical := by
  induction fs generalizing s with
  | nil => exact old
  | cons f fs ih =>
    apply ih
    apply NativeColdValidity.charged slots loc rows src base
    exact NativeCappedSweep.preserved (NativeColdForce.step slots leaders c d f) d (services f) _
      (NativeColdForceLaw.measured slots leaders loc rows src base c d f) (law f) s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ old

theorem run (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path g t)
    (mem : Saved k p) (s : State A T g h) (old : Live slots loc rows src base s) :
    Live slots loc rows src base (NativeCappedProgram.run slots leaders loc rows k p win path mem s).1 := by
  induction k generalizing t win s with
  | zero => exact terminal slots loc rows src base p win path s old
  | succ k ih =>
    cases p with
    | inl p => exact terminal slots loc rows src base p win path s old
    | inr group =>
      rw [NativeCappedProgram.run]
      apply frames slots leaders loc rows src base
      · intro f i resident live valid;exact ih _ _ _ _ _ valid
      · exact NativeColdValidity.charged slots loc rows src base s _ old

theorem begun (p : Program G pts h k g) (book : ClosedPhysicalRoot.Book A T) (force : A → ℝ) (lo : ℝ)
    (hi : Cut ℝ) (sound : Sound G src point book.physical) :
    Live slots loc rows src book.next (NativeCappedProgram.begin slots leaders loc rows p lo hi
      (NativeColdPhysical.mount slots (NativePhysicalCalendar.initial book force lo))).1 :=
  run slots leaders loc rows src book.next _ _ _ _ _ _ (NativeColdValidity.mount slots loc rows src book force lo sound)

end UndirectedSSSP.NativeCappedValidity
