import NativeCappedWaitingLedger
import NativeCappedFrontierExecution

/-! The concrete recursive child dispatcher supplies the data needed
by the amortized waiting proof. Its visited children can only decrease
a raw key, and every local and exterior decrease preserves the root's
fixed reached register. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeCappedWaitingExecution
open scoped NNReal
open NativeColdPhysical (State)
open NativeColdProgram (Program Window Terminal Saved Loop)
open NativeColdOffers (Handles)
open NativeColdOrder (Service)
open NativeClockPhysical (Path)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open NativeCappedWaitingScan (Drop)
open OriginalOutput (Graph)
variable {A T V I M : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (rows : PhysicalBusiness.GraphRows G point)

theorem leaf (x : MarkTree.Site full) (p : NativeClockMachine.Parent tag) (cuts : MarkTree.Site full → NativeCuts.Cut ℝ) (s : State A T full h) :
    (NativeColdObservation.visit slots loc rows x p cuts s).1.store.machine.reached=s.store.machine.reached := by
  unfold NativeColdObservation.visit
  cases loc.handle x with
  | none => rfl
  | some a =>
    dsimp only;split
    · rfl
    · cases NativeColdObservation.selected p (s.store.machine.key a) with
      | none => rfl
      | some z =>
        let fire := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
        let act := ClosedPhysicalRoot.work loc.ports rows (NativePhysicalCalendar.cutsFor loc cuts) a z s.store.machine.body
        let warm := {s.store.machine with body:=act.1,finished:=fun b => b==a || s.store.machine.finished b}
        have eq := congrArg (fun v => v.machine.reached) (NativeCappedKeyDrops.callback slots loc rows x a cuts fire s)
        exact eq.trans (NativeCappedOfferBook.delivered warm act.2).1

omit [DecidableEq T] in
private theorem frames (c : NativeGapRelease.Children G pts m) (d : NativeColdPivot.Directory h m) (visits : (f : Frame w) → Service A T full h m M)
    (keeps : ∀f i mem live,((visits f).visit i mem live).1.store.machine.reached=live.store.machine.reached)
    (fs : List (Frame w)) (s : Loop A T full h m M) :
    (NativeCappedProgram.frames slots leaders c d visits fs s).physical.store.machine.reached=s.physical.store.machine.reached := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    refine (ih _).trans ?_
    exact NativeCappedSweep.preserved (NativeColdForce.step slots leaders c d f) d (visits f) (fun v => v.store.machine.reached=s.physical.store.machine.reached)
      (fun r bits live prior => (NativeCappedKeyDrops.step slots c d f leaders r bits live).reached.trans prior)
      (fun i mem live prior => (keeps f i mem live).trans prior) s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ rfl

theorem reached (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path full t) (mem : Saved k p) (s : State A T full h) :
    (NativeCappedKernel.run slots leaders (NativeCappedKernel.callback slots loc rows) k p win path mem s).1.store.machine.reached=s.store.machine.reached := by
  rw [NativeCappedKernel.physical]
  have term {t} (p : Terminal t) (win : Window) (path : Path full t) (s : State A T full h) :
      (NativeCappedProgram.terminal slots loc rows p win path s).1.store.machine.reached=s.store.machine.reached := by
    cases p with
    | quiet => rfl
    | leaf => exact leaf slots loc rows _ _ _ _
  induction k generalizing t win s with
  | zero => exact term p win path s
  | succ k ih =>
    cases p with
    | inl p => exact term p win path s
    | inr g =>
      rw [NativeCappedProgram.run]
      exact frames slots leaders g.gaps g.directory _ (fun _ _ v live => ih _ _ _ v.2 live) _ _

theorem drop (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path full t) (mem : Saved k p) (s : State A T full h) :
    Drop s (NativeCappedKernel.run slots leaders (NativeCappedKernel.callback slots loc rows) k p win path mem s).1 :=
  ⟨fun a => NativeCappedKernel.physical slots leaders loc rows k p win path mem s ▸
    NativeCappedWaitingBoundary.run slots leaders loc rows k p win path mem s a,
   reached slots leaders loc rows k p win path mem s⟩

end UndirectedSSSP.NativeCappedWaitingExecution
