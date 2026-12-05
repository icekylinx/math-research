import NativeCappedCallTrace
import NativeObservedGroupWaiting

/-! Count all failures in the physical interpreter, including work by
recursive children. The charged child receives its actual saved memo
and the state after the left residual. -/
noncomputable section
namespace UndirectedSSSP.NativeObservedRecursiveProbes
open scoped NNReal
open NativeColdProgram (Program Group Saved Window)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeCappedChildService (dispatch)
open NativeClockMachine (Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativePhysicalCalendar (Addressing)
open NativeSplitBlocks (Index)
open NativeCappedCallTrace (Call)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (rows : MarkTree.Site full→PhysicalBusiness.GraphRows G point)

def children (g : Group G pts h (Program G pts h k) t) (w : Window) (path : Path full t) (mem : Saved (k+1) (.inr g))
    (s : State A T full h) :=
  let z := (NativeCappedProgram.refresh g.range mem.cursor mem.first w.2.lo s).1
  let call := NativeClockMachine.enter g.width g.positive g.reserve w.2 mem.cursor (fun _ => some z)
  NativeCappedCallTrace.frames g.directory slots leaders g.gaps
    (dispatch slots leaders g (NativeObservedWaitingExecution.visitor slots loc rows) path) call.frames
    (NativeObservedGroupWaiting.initial g w mem s)

def failed : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) → Window → Path full t →
    Saved k p → State A T full h → Nat
  | 0,_,_,_,_,_,_ => 0
  | _+1,_,.inl _,_,_,_,_ => 0
  | k+1,_,.inr g,w,path,mem,s =>
    let local_ := (NativeObservedGroupWaiting.observed slots leaders loc rows g w path mem s).counts.surviving
    local_ + ((children slots leaders loc rows g w path mem s).map fun (f,hit) =>
      failed k (g.child hit.memo.1) ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (g.route hit.memo.1) path) hit.memo.2 hit.before).sum

end UndirectedSSSP.NativeObservedRecursiveProbes
