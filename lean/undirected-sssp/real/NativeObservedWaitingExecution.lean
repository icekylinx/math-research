import NativeCappedWaitingExecution

/-! Key monotonicity and reached-register preservation for a real callback
whose physical row family is chosen at its observed address. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeObservedWaitingExecution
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
open MarkTree (Site)
variable {A T V I M : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full)
  (rows : Site full→PhysicalBusiness.GraphRows G point)

def visitor : NativeCappedKernel.Visitor A T full h :=
  fun x _ p cuts s => NativeColdObservation.visit slots loc (rows x) x p cuts s

omit [DecidableEq T] in
private theorem frames (c : NativeGapRelease.Children G pts m) (d : NativeColdPivot.Directory h m)
    (visits : (f : Frame w) → Service A T full h m M)
    (keeps : ∀f i mem live,Drop live ((visits f).visit i mem live).1)
    (fs : List (Frame w)) (s : Loop A T full h m M) :
    Drop s.physical (NativeCappedProgram.frames slots leaders c d visits fs s).physical := by
  induction fs generalizing s with
  | nil => exact ⟨fun _ => le_rfl,rfl⟩
  | cons f fs ih =>
    let result := NativeCappedSweep.frame (NativeColdForce.step slots leaders c d f) d (visits f) s.items s.opened s.physical
    let next : Loop A T full h m M := ⟨NativeColdProgram.fee result.1.state (1+s.items.length+result.1.served+result.2.length),result.1.opened,result.2⟩
    have step : Drop s.physical next.physical := by
      have kept : Drop s.physical (NativeCappedSweep.sweep (NativeColdForce.step slots leaders c d f) d (visits f)
          s.items ⟨s.physical,s.opened,[],0,0,0,0⟩).state := by
        apply NativeCappedSweep.preserved (NativeColdForce.step slots leaders c d f) d (visits f)
          (fun live => Drop s.physical live) _ _ s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ ⟨fun _ => le_rfl,rfl⟩
        · intro r bits live old
          have moved := NativeCappedKeyDrops.step slots c d f leaders r bits live
          exact ⟨fun a => (moved.keys a).trans (old.keys a),moved.reached.trans old.reached⟩
        · intro i mem live old
          have moved := keeps f i mem live
          exact ⟨fun a => (moved.keys a).trans (old.keys a),moved.reached.trans old.reached⟩
      exact ⟨kept.keys,kept.reached⟩
    have rest := ih next
    exact ⟨fun a => (rest.keys a).trans (step.keys a),rest.reached.trans step.reached⟩

theorem drop (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path full t) (mem : Saved k p) (s : State A T full h) :
    Drop s (NativeCappedKernel.run slots leaders (visitor slots loc rows) k p win path mem s).1 := by
  have term {t} (p : Terminal t) (win : Window) (path : Path full t) (s : State A T full h) :
      Drop s (NativeCappedKernel.terminal (visitor slots loc rows) p win path s).1 := by
    cases p with
    | quiet => exact ⟨fun _ => le_rfl,rfl⟩
    | leaf b =>
      exact ⟨fun a => NativeCappedWaitingBoundary.callback slots loc (rows (path.embed (.vertex b))) _ a _ _ _,
        NativeCappedWaitingExecution.leaf slots loc (rows (path.embed (.vertex b))) _ _ _ _⟩
  induction k generalizing t win s with
  | zero => exact term p win path s
  | succ k ih =>
    cases p with
    | inl p => exact term p win path s
    | inr g =>
      rw [NativeCappedKernel.run]
      let z := NativeCappedProgram.refresh g.range mem.cursor mem.first win.2.lo s
      let go := NativeClockMachine.enter g.width g.positive g.reserve win.2 mem.cursor (fun _ => some z.1)
      let start : Loop A T full h g.count (NativeCappedChildService.Memo g) :=
        ⟨NativeColdProgram.fee s (1+z.2+go.tested+go.setup+go.probes),mem.opened,mem.items⟩
      have done_ := frames slots leaders g.gaps g.directory (NativeCappedChildService.dispatch slots leaders g (visitor slots loc rows) path)
        (fun f _ (v : NativeCappedChildService.Memo g) live => ih _ _ _ v.2 live) go.frames start
      exact ⟨done_.keys,done_.reached⟩

end UndirectedSSSP.NativeObservedWaitingExecution
