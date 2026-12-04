import NativeCappedWaitingExecution

/-! The actual capped group obtains its own frame laws from its compiled
children. Its local failed probes are paid by the incoming residual
credit and adjacent-gap bank. The cash-out coordinate uses the last
nominal right boundary actually visited, even for an empty invocation. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeCappedGroupWaiting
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

def close (w origin : ℝ) (fs : List (Frame w)) : ℝ := fs.foldr (fun f t => max (f.nominal+w) t) origin

theorem close_ge (w origin : ℝ) (fs : List (Frame w)) : origin≤close w origin fs ∧ ∀f∈fs,f.nominal+w≤close w origin fs := by
  induction fs with
  | nil => exact ⟨le_rfl,fun _ no => by cases no⟩
  | cons f fs ih =>
    refine ⟨ih.1.trans (le_max_right ..),?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact le_max_left .. 
    · exact (ih.2 x mem).trans (le_max_right ..)

theorem close_le (w origin u : ℝ) (fs : List (Frame w)) (before : origin≤u) (bound : ∀f∈fs,f.nominal+w≤u) :
    close w origin fs≤u := by
  induction fs with
  | nil => exact before
  | cons f fs ih => exact max_le (bound f List.mem_cons_self) (ih (fun x mem => bound x (List.mem_cons_of_mem _ mem)))

theorem entered {w : ℝ} {p : NativeClockMachine.Parent tag} {pos : 0<w} {v : NativeClockMachine.Visit w}
    (o : Opening w pos p v) (f : Frame w) (used : f∈v.frames) : f.cap=o.entry.cap ∧ o.at_≤f.nominal := by
  rw [o.chosen] at used
  obtain ⟨s,mem,rfl⟩ := List.mem_map.mp used
  refine ⟨rfl,?_⟩
  change s∈(NativeLocalCursor.resume ⟨w,pos,o.entry.cap⟩ p.lo p.hi o.entry.next).cells at mem
  rw [o.cursor] at mem
  exact (NativeCappedWaitingCells.separated _ _ _ o.at_).1 _ mem

variable {h k : Nat} {t full : MarkTree.Tree ℝ}
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (rows : PhysicalBusiness.GraphRows G point)
variable (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A)
variable (w : Window) (path : Path full t) (mem : Saved (k+1) (.inr g)) (s : State A T full h)
local notation "visitor" => NativeCappedKernel.callback slots loc rows
local notation "latest" => NativeCappedProgram.refresh g.range mem.cursor mem.first w.2.lo s
local notation "visit" => NativeClockMachine.enter g.width g.positive g.reserve w.2 mem.cursor (fun _ => some (latest).1)
local notation "services" => dispatch slots leaders g (visitor) path
local notation "need" => nested g (fun i => data k (g.child i))

def initial : Loop A T full h g.count (NativeCappedChildService.Memo g) :=
  ⟨fee s (1+(latest).2+(visit).tested+(visit).setup+(visit).probes),mem.opened,mem.items⟩
local notation "start" => initial g w mem s

def observed := NativeCappedProbeLedger.ledger slots leaders g.gaps g.directory (services) (visit).frames ⟨start,{}⟩
local notation "observation" => observed slots leaders loc rows g w path mem s

theorem interpreted :
    (observation).current.physical=(NativeCappedProgram.run slots leaders loc rows (k+1) (.inr g) w path mem s).1 := by
  apply Eq.trans _ (congrArg Prod.fst (NativeCappedKernel.physical slots leaders loc rows (k+1) (.inr g) w path mem s))
  exact congrArg (·.physical) (NativeCappedProbeLedger.state slots leaders g.gaps g.directory (services) (visit).frames ⟨start,{}⟩)

theorem charged (shape : Shape slots leaders (k+1) (.inr g) name) (layout : Layout slots (k+1) (.inr g) name)
    (matching : ∀i,Matches k (g.child i) (g.directory.bounds.get i))
    (links : ∀x,loc.handle (path.embed x)=name x) (faith : NativeCappedRouteCuts.Faithful path)
    (P : State A T full h→Prop) (law : Business slots loc.handle loc.address (visitor) P)
    (mask : Index h → Prop) (bank : Bank slots s mask) (fences : (data (k+1) (.inr g) mem).Current g.range mask)
    (old : P s) (opened : ∀a,s.store.machine.reached a≤w.2.lo) (o : Opening g.width g.positive w.2 (visit))
    (stock : NativeCappedCheckpoint.Stored shape.1.bands (home g name) (parked slots leaders g name shape (max o.at_ w.2.lo) o.entry.cap)
      mem.opened mem.items s.store.machine.finished) (floor : ∀a,Own name a→Above a (max o.at_ w.2.lo) s) :
      ((observation).counts.surviving:ℝ)*g.width+
        rent shape.1.bands g.gaps g.width o.entry.cap (close g.width o.at_ (visit).frames) (observation).current≤
        rent shape.1.bands g.gaps g.width o.entry.cap o.at_ (start) := by
  have chain : NativeCappedContacts.Chain (max o.at_ w.2.lo) (min w.2.hi.endpoint o.entry.cap) ((visit).frames.map Frame.slice) := by
    rw [congrArg (fun v : NativeClockMachine.Visit g.width => v.frames.map Frame.slice) o.chosen]
    exact NativeCappedContacts.advanced _ _ _ _ _ _ _ o.cursor o.fits
  let leased := fun bound => parked slots leaders g name shape bound o.entry.cap
  have control := NativeClockMachine.ordered g.width g.positive g.reserve w.2 mem.cursor (fun _ => some (latest).1)
  have laws (f : Frame g.width) (used : f∈(visit).frames) : NativeCappedFrontierFrame.Laws shape.1.bands slots leaders g.gaps g.directory f
      (home g name) (need) (leased f.slice.lower) (leased f.slice.rightCut.endpoint) ((services) f) P := by
    dsimp only [leased]
    rw [←(entered o f used).1]
    have region := NativeSchedule.accepted_le (control.inside f used).2.2
    apply NativeCappedFrontierDispatch.compiled slots leaders loc.handle loc.address (visitor) P law g name shape layout matching path links faith f region
    intro i child live cm valid kept req low logged
    apply NativeCappedFrontierExecution.run slots leaders loc.handle loc.address (visitor) P law k (g.child i) _ _ (shape.2 i) (layout.2 i)
      (matching i) ⟨_,.localCell f⟩ _ _ (NativeCappedRouteCuts.descended f (g.route i) path faith) child live cm valid kept region req low logged
    intro x;rw [NativeCappedShape.embedded,links];rfl
  have free := NativeCappedFrontierExecution.free slots loc.handle loc.address (visitor) P law
  have drops (f : Frame g.width) (i) (v : NativeCappedChildService.Memo g) (live) :
      NativeCappedWaitingScan.Drop live (((services) f).visit i v live).1 :=
    NativeCappedWaitingExecution.drop slots leaders loc rows k (g.child v.1) ⟨_,.localCell f⟩ _ v.2 live
  have finish := close_ge g.width o.at_ (visit).frames
  have bound := NativeCappedWaitingLedger.ledger_bound shape.1.bands g.gaps g.width slots leaders g.directory (home g name) layout.1.anchor
    (need) leased (services) P free drops (visit).frames _ _ chain laws o.entry.cap o.at_ _ finish.1
    (fun f used => (entered o f used).1) (fun f used => (entered o f used).2) finish.2
    (NativeCappedWaitingCells.enter ..) ⟨start,{}⟩ mask bank ((NativeCappedFenceCache.flattened ..).mp fences) stock
    (fun i a ⟨x,here⟩ => floor a ⟨embed (g.route i) x,here⟩) (free s _ old) (fun a => (opened a).trans (le_max_right ..))
  unfold observed
  simpa only [Nat.cast_zero,zero_mul,zero_add] using bound

theorem group (shape : Shape slots leaders (k+1) (.inr g) name) (layout : Layout slots (k+1) (.inr g) name)
    (matching : ∀i,Matches k (g.child i) (g.directory.bounds.get i))
    (links : ∀x,loc.handle (path.embed x)=name x) (faith : NativeCappedRouteCuts.Faithful path)
    (P : State A T full h→Prop) (law : Business slots loc.handle loc.address (visitor) P)
    (mask : Index h → Prop) (bank : Bank slots s mask) (fences : (data (k+1) (.inr g) mem).Current g.range mask)
    (inside : w.2.lo≤w.2.hi.endpoint) (ready : Request slots leaders (k+1) (.inr g) name shape w.2 mem s.store.machine.finished)
    (clock : ∀a,Own name a → Above a w.2.lo s) (old : P s) (opened : ∀a,s.store.machine.reached a≤w.2.lo) :
    ∃o : Opening g.width g.positive w.2 (visit),
      ((observation).counts.surviving:ℝ)*g.width+
        rent shape.1.bands g.gaps g.width o.entry.cap (close g.width o.at_ (visit).frames) (observation).current≤
        rent shape.1.bands g.gaps g.width o.entry.cap o.at_ (start) := by
  obtain ⟨o,stock,floor⟩ := NativeCappedFrontierLaunch.prepared slots leaders g name shape w.2 mem s layout.1 inside mask bank fences ready clock
  exact ⟨o,charged slots leaders loc rows g name w path mem s shape layout matching links faith P law mask bank fences old opened o stock floor⟩
end UndirectedSSSP.NativeCappedGroupWaiting
