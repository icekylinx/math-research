import NativeSoftBodyWarmProgram

/-! The header page and the body carry follow the instrumented sweep itself.
The additional natural number accumulates the returned failed selector
queries throughout all nested frames. No sweep is replayed. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyMeasuredWarm

open NativeSoftBodyWarmProgram (Resident context opening observing Select)
open scoped NNReal
open NativeClockMachine (Parent Memo Visit)
open NativeCappedAuxSweep (Context Action Log log issued)
open NativeSoftBodyWarmOpenings (Header Cached)
open NativeColdPhysical (State)
open NativeColdGeometry (View)
open NativeColdBuild (Packet)
open NativeColdOffers (Handles)
open NativeColdProgram (Program Window Saved)
open NativeSoftBodyFusedTraversal (Cursor)
open NativeSoftBodyFusedProgram (Matches TerminalAt)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V I U : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {ctx : Context (Log A T full) U}
variable (slots : Handles A h) (leaders : Array (Index h)) (business : NativeCappedKernel.Visitor A T full h)
variable (root : View A none full) (room : Nat) (table : Array (Option (Packet G pts)))

def leaf (callback : Select business root room ctx) :
    NativeSoftBodyFusedTraversal.Leaf (h:=h) business root room (NativeSoftBodyMeasuredFrames.carrying (context ctx room)) := by
  intro b tag v win id parent c fit space within s
  exact NativeSoftBodyMeasuredFrames.lift (observing business root room callback win c fit space within s)

def opened : NativeSoftBodyFusedTraversal.Open (h:=h) (NativeSoftBodyMeasuredFrames.carrying (context ctx room)) := by
  intro w tag id parent span p prior v made state
  exact NativeSoftBodyMeasuredFrames.lift (opening ctx room id parent span p prior v made state)

def run (callback : Select business root room ctx) (k : Nat) {t} (program : Program G pts h k t)
    (win : Window) {tag} {view : View A tag t} {id parent} (c : Cursor root view id parent room)
    (checked : Matches table room k program view id parent) (within : NativeSoftBodyObservedPath.Packed c.pos win.2) (cache : Saved k program) (s : State A T full h)  :=
  NativeSoftBodyFusedTraversal.meteredWith slots leaders business root room table (leaf business root room callback)
    (NativeSoftBodyMeasuredFrames.count (context ctx room)) (opened (ctx:=ctx) room)
    k program win c checked within cache s

end UndirectedSSSP.NativeSoftBodyMeasuredWarm
