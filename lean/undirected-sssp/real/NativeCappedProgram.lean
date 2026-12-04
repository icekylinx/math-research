import NativeCappedSweep

/-! The sparse physical root program with permanent-cap exhaustion.
A child first reads its isolated live range at the instant it is
actually serviced, after all earlier residual visits. A saved child
reuses its permanent origin, cap and cursor without another minimum. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedProgram

open scoped NNReal
open NativeColdProgram (Terminal Program Saved Local Loop Window fresh fee retain)
open NativeColdOffers (Handles Synced)
open NativeColdPhysical (State)
open NativeColdIntervals (Range Includes)
open NativeColdOrder (Service Item)
open NativeColdPivot (Directory)
open NativeClockMachine (Frame Memo)
open NativeClockPhysical (Path)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
open NativeSplitBlocks (Index)
open NativeSplitInvariant (Correct)
open NativeSplitScopes (Span)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type}

def refresh (r : Range h) (entry : Option Memo) (prior lower : ℝ) (s : State A T full h) : ℝ × Nat :=
  match entry with
  | some _ => (prior,0)
  | none =>
    let actual := NativeSplitBank.query 3 h s.store.bank r.first r.last
    (max lower (min prior ((actual.state.2 : Option ℝ).getD prior)),actual.work+1)

theorem reused (r : Range h) (saved : Memo) (prior lo : ℝ) (s : State A T full h) :
    refresh r (some saved) prior lo s=(prior,0) := rfl

theorem current (slots : Handles A h) (r : Range h) (prior lo : ℝ) (s : State A T full h) {mask : Index h → Prop}
    (saved : Synced slots s.store) (aligned : Correct 3 h s.store.bank mask) (span : Span mask r.first r.last)
    (x : Index h) (a : A) (inside : Includes r x) (named : slots.names.get x=some a) :
    let quote := refresh r none prior lo s
    ∃i b, Includes r i ∧ slots.names.get i=some b ∧ quote.1=max lo (min prior (s.store.machine.key b)) ∧
      s.store.machine.key b≤s.store.machine.key a ∧ quote.2≤80 := by
  let actual := NativeSplitBank.query 3 h s.store.bank r.first r.last
  obtain ⟨b,loc,real,eq,less⟩ := NativeColdAdmission.attained slots r s saved aligned span x a inside named
  refine ⟨actual.state.1,b,loc,real,?_,less,?_⟩
  · change max lo (min prior ((actual.state.2:Option ℝ).getD prior))=_
    change actual.state.2=(s.store.machine.key b:NativeSplitRegisters.Price) at eq
    rw [eq];rfl
  · have cost := NativeSplitBank.query_work 3 h s.store.bank r.first r.last
    change actual.work+1≤80
    change actual.work≤79 at cost
    omega

variable [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {points : Anchors A V} {point : T → V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (rows : GraphRows G point)

def terminal {t : MarkTree.Tree ℝ} (p : Terminal t) (win : Window) (path : Path full t) (s : State A T full h) :
    State A T full h × Option Unit :=
  match p with
  | .quiet _ => (s,none)
  | .leaf b => NativeColdObservation.visit slots loc rows (path.embed (.vertex b)) win.2
      (path.lift fun _ => win.2.hi) (fee s 1)

def frames (c : Children G points m) (d : Directory h m) (services : (f : Frame w) → Service A T full h m M)
    (fs : List (Frame w)) (s : Loop A T full h m M) : Loop A T full h m M :=
  fs.foldl (fun a f =>
    let result := NativeCappedSweep.frame (NativeColdForce.step slots leaders c d f) d (services f) a.items a.opened a.physical
    ⟨fee result.1.state (1+a.items.length+result.1.served+result.2.length),result.1.opened,result.2⟩) s

def run : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G points h k t) → Window → Path full t →
    Saved k p → State A T full h → State A T full h × Option (Saved k p)
  | 0,_,p,win,path,_,s => terminal slots loc rows p win path s
  | _+1,_,.inl p,win,path,_,s => terminal slots loc rows p win path s
  | k+1,_,.inr g,win,path,old,s =>
    let latest := refresh g.range old.cursor old.first win.2.lo s
    let visit := NativeClockMachine.enter g.width g.positive g.reserve win.2 old.cursor (fun _ => some latest.1)
    let serve : (f : Frame g.width) → Service A T full h g.count ((i : Fin (g.count+1)) × Saved k (g.child i)) := fun f =>
      ⟨fun selected => ⟨selected.index,fresh k (g.child selected.index) selected.key⟩,
       fun _ resident live =>
         let i := resident.1
         let below := NativeColdTerminal.descend f (g.route i) path
         let result := run k (g.child i) ⟨_,.localCell f⟩ below resident.2 live
         (result.1,result.2.map (fun mem => ⟨i,mem⟩))⟩
    let start := fee s (1+latest.2+visit.tested+visit.setup+visit.probes)
    let end_ := frames slots leaders g.gaps g.directory serve visit.frames ⟨start,old.opened,old.items⟩
    let cache : Local h g.count _ := ⟨latest.1,visit.saved,end_.opened,end_.items⟩
    (end_.physical,if retain visit.saved then some cache else none)

def begin (p : Program G points h k full) (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) :=
  run slots leaders loc rows k p ⟨none,.root lo hi⟩ ⟨id,id⟩ (fresh k p lo) s

end UndirectedSSSP.NativeCappedProgram
