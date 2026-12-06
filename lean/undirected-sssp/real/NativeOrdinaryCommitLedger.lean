import NativeCappedIndexedJob
import NativeCappedVisitor

/-! Each committed indexed callback retires its own handle. Thus
the numerical address stream on a persistent atom is duplicate-free
even when it is resumed between individual exterior cells. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryCommitLedger
open scoped NNReal
open NativeColdPhysical (State)
open NativeColdProgram (Program Terminal Saved Window Loop fee)
open NativeColdOffers (Handles)
open NativeClockMachine (Parent Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativePhysicalCalendar (Addressing Sample)
open NativeColdOrder (Service)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I M : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T g) (rows : PhysicalBusiness.GraphRows G point)
def history (s : State A T g h) := s.samples.map Sample.handle
def Valid (s : State A T g h) := (history s).Nodup ∧ ∀a∈history s,s.store.machine.finished a=true

omit [DecidableEq A] [DecidableEq T] in
theorem admin (s t : State A T g h) (samples : t.samples=s.samples) (flags : t.store.machine.finished=s.store.machine.finished) (old : Valid s) : Valid t := by
  simpa only [Valid,history,samples,flags] using old

theorem leaf (x : MarkTree.Site g) (p : Parent tag) (cuts : MarkTree.Site g→NativeCuts.Cut ℝ) (s : State A T g h) (old : Valid s) :
    Valid (NativeColdObservation.visit slots loc rows x p cuts s).1 := by
  unfold NativeColdObservation.visit
  cases loc.handle x with
  | none => exact old
  | some a =>
    dsimp only
    split
    · exact old
    · rename_i fresh
      cases chosen : NativeColdObservation.selected p (s.store.machine.key a) with
      | none => exact old
      | some z =>
        let fire := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
        let out := NativeColdPhysical.callback slots loc rows x a cuts fire s
        have changes := NativeCappedLeafEffects.callback slots loc rows x a cuts fire s
        change out.store.machine.finished=_ at changes
        have next : history out=a::history s := rfl
        change Valid out
        constructor
        · rw [next,List.nodup_cons]
          exact ⟨fun h => fresh (old.2 _ h),old.1⟩
        · intro b inB
          rw [changes]
          rw [next,List.mem_cons] at inB
          rcases inB with rfl|before
          · simp
          · simp [old.2 _ before]

omit [DecidableEq T] in
theorem sweep (gaps : NativeGapRelease.Children G pts m) (d : NativeColdPivot.Directory h m) (services : (f : Frame w) → Service A T g h m M)
    (visits : ∀f, NativeColdPreserve.Visits Valid (services f)) (fs : List (Frame w)) (s : Loop A T g h m M) (old : Valid s.physical) :
    Valid (NativeCappedProgram.frames slots leaders gaps d services fs s).physical := by
  induction fs generalizing s with
  | nil => exact old
  | cons f fs ih =>
    apply ih
    apply NativeCappedSweep.preserved (NativeColdForce.step slots leaders gaps d f) d (services f) Valid _ (visits f) s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ old
    intro r tags live prior
    exact admin _ _ (NativeCappedKeyDrops.step slots gaps d f leaders r tags live).samples (NativeCappedMarks.actual slots gaps d f leaders r tags live).1 prior

theorem run (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path g t) (mem : Saved k p) (s : State A T g h) (old : Valid s) :
    Valid (NativeCappedProgram.run slots leaders loc rows k p win path mem s).1 := by
  have term {u} (a : Terminal u) (win : Window) (path : Path g u) (s : State A T g h) (prior : Valid s) :
      Valid (NativeCappedProgram.terminal slots loc rows a win path s).1 := by
    cases a with
    | quiet => exact prior
    | leaf => exact leaf slots loc rows _ _ _ _ prior
  induction k generalizing t win s with
  | zero => exact term p win path s old
  | succ k ih =>
    cases p with
    | inl a => exact term a win path s old
    | inr g =>
      rw [NativeCappedProgram.run]
      exact sweep slots leaders g.gaps g.directory _ (fun _ _ mem state prior => ih _ _ _ mem.2 state prior) _ _ old

theorem indexed (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows a r) (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path g t) (mem : Saved k p) (s : State A T g h) (old : Valid s) :
    Valid (NativeCappedKernel.run slots leaders (NativeCappedIndexedJob.visitor slots loc dispatch) k p win path mem s).1 := by
  rw [NativeCappedIndexedJob.visitor_exact,NativeCappedKernel.physical]
  exact run slots leaders loc rows k p win path mem s old

end UndirectedSSSP.NativeOrdinaryCommitLedger
