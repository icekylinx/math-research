import NativeObservedGroupWaiting
import NativeCappedWaitingLaunch

/-! The observed failed probes of a real cold or warm invocation plus
the credit retained by its outgoing cursor fit its incoming balance.
Every emitted child window carries its genuine persistent grid. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeObservedWaitingVisit
open scoped NNReal
open NativeColdPhysical (State)
open NativeColdProgram (Program Group Window Saved Loop fee)
open NativeColdOffers (Handles)
open NativeColdOrder (Service)
open NativeClockMachine (Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativeCappedShape (Own Shape embed)
open NativeCappedTemporalLayout (Layout)
open NativeCappedFenceCache (data nested)
open NativeCappedFenceSweep (Bank)
open NativeCappedChildService (Request home parked dispatch)
open NativeCappedFrontierFloor (Above)
open NativeCappedFrontierDispatch (Business)
open NativeCappedPause (Opening)
open NativeCappedProgramRanges (Matches)
open NativeCappedProbeLedger (Observation)
open NativeCappedWaitingLedger (rent)
open NativePhysicalCalendar (Addressing)
open NativeSplitBlocks (Index)
open MarkTree (Site)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

open NativeCappedNormalizedCursor (Registered Stored)
open NativeCappedWaitingCursor (left)
open NativeCappedWaitingLaunch (available)
variable {h k : Nat} {t full : MarkTree.Tree ℝ}
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (rows : MarkTree.Site full→PhysicalBusiness.GraphRows G point)
variable (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A)
variable (w : Window) (path : Path full t) (mem : Saved (k+1) (.inr g)) (s : State A T full h)
local notation "visitor" => NativeObservedWaitingExecution.visitor slots loc rows
local notation "latest" => NativeCappedProgram.refresh g.range mem.cursor mem.first w.2.lo s
local notation "visit" => NativeClockMachine.enter g.width g.positive g.reserve w.2 mem.cursor (fun _ => some (latest).1)

local notation "record" => NativeObservedGroupWaiting.observed slots leaders loc rows g w path mem s
theorem debit (shape : Shape slots leaders (k+1) (.inr g) name) (layout : Layout slots (k+1) (.inr g) name)
    (matching : ∀i,Matches k (g.child i) (g.directory.bounds.get i))
    (links : ∀x,loc.handle (path.embed x)=name x) (faith : NativeCappedRouteCuts.Faithful path)
    (P : State A T full h→Prop) (law : Business slots loc.handle loc.address (visitor) P)
    (mask : Index h → Prop) (bank : Bank slots s mask) (fences : (data (k+1) (.inr g) mem).Current g.range mask)
    (old : P s) (opened : ∀a,s.store.machine.reached a≤w.2.lo)
    (ready : Request slots leaders (k+1) (.inr g) name shape w.2 mem s.store.machine.finished)
    (clock : ∀a,Own name a→Above a w.2.lo s) (fits : w.2.hi.Admits w.2.lo)
    (base : ℝ) (registered : Registered base w.2) (norm : ∀v,w.1=some v→(∃i:Nat,v=(i:ℝ)*g.width) ∨ 2*g.reserve<v)
    (cached : ∀m,mem.cursor=some m→Stored w.1 base g.width w.2.cap w.2.lo m) :
    ((record).counts.surviving:ℝ)*g.width + left shape.1.bands g.gaps g.width (visit).saved (record).current ≤
      available slots leaders g name shape w mem s ∧
    (∀m,(visit).saved=some m→Stored w.1 base g.width w.2.cap w.2.hi.endpoint m) ∧
    ∃origin, ∀f∈(visit).frames,Registered origin (NativeClockMachine.Parent.localCell f) := by
  obtain ⟨o,stock,lower,carry,eligible,onGrid,income⟩ :=
    NativeCappedWaitingLaunch.prepared slots leaders g name shape w mem s layout.1 mask bank fences ready clock fits base registered norm cached
  have charged := NativeObservedGroupWaiting.charged slots leaders loc rows g name w path mem s shape layout matching links faith P law
    mask bank fences old opened o stock lower
  obtain ⟨rest,stored,frames⟩ := NativeCappedWaitingCursor.pause shape.1.bands g.gaps g.width o (record).current base registered carry eligible onGrid
  exact ⟨(add_le_add_right rest _).trans (charged.trans income),stored,o.entry.origin,frames⟩

end UndirectedSSSP.NativeObservedWaitingVisit
