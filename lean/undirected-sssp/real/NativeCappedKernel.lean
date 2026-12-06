import NativeCappedProgram

/-! The persistent evaluator shared by the ordinary quotient and the
physical role evaluator. A caller supplies the terminal operation at a
real original site; silent subtrees are skipped. Both kinds of caller
use the same capped cursor, blocked minimum, physical neighbor offers,
cache representation, ordered residual sweep and accounting. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedKernel

open scoped NNReal
open NativeColdProgram (Terminal Program Saved Local Window fresh fee retain)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeColdOrder (Service)
open NativeClockMachine (Parent Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
open NativeCuts (Cut)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

abbrev Visitor (A T : Type) (full : MarkTree.Tree ℝ) (h : Nat) :=
  (x : Site full) → {tag : Option ℝ} → Parent tag → (Site full → Cut ℝ) → State A T full h → State A T full h × Option Unit

def terminal (business : Visitor A T full h) (p : Terminal t) (win : Window) (path : Path full t) (s : State A T full h) :
    State A T full h × Option Unit :=
  match p with
  | .quiet _ => (s,none)
  | .leaf b => business (path.embed (.vertex b)) win.2 (path.lift fun _ => win.2.hi) (fee s 1)

variable [DecidableEq A] (slots : Handles A h) (leaders : Array (Index h)) (business : Visitor A T full h)

def run : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) → Window → Path full t →
    Saved k p → State A T full h → State A T full h × Option (Saved k p)
  | 0,_,p,win,path,_,s => terminal business p win path s
  | _+1,_,.inl p,win,path,_,s => terminal business p win path s
  | k+1,_,.inr g,win,path,old,s =>
    let latest := NativeCappedProgram.refresh g.range old.cursor old.first win.2.lo s
    let visit := NativeClockMachine.enter g.width g.positive g.reserve win.2 old.cursor (fun _ => some latest.1)
    let serve : (f : Frame g.width) → Service A T full h g.count ((i : Fin (g.count+1)) × Saved k (g.child i)) := fun f =>
      ⟨fun selected => ⟨selected.index,fresh k (g.child selected.index) selected.key⟩,
       fun _ resident live =>
         let i := resident.1
         let below := NativeColdTerminal.descend f (g.route i) path
         let result := run k (g.child i) ⟨_,.localCell f⟩ below resident.2 live
         (result.1,result.2.map (fun mem => ⟨i,mem⟩))⟩
    let start := fee s (1+latest.2+visit.tested+visit.setup+visit.probes)
    let end_ := NativeCappedProgram.frames slots leaders g.gaps g.directory serve visit.frames ⟨start,old.opened,old.items⟩
    let cache : Local h g.count _ := ⟨latest.1,visit.saved,end_.opened,end_.items⟩
    (end_.physical,if retain visit.saved then some cache else none)

def begin (p : Program G pts h k full) (lo : ℝ) (hi : Cut ℝ) (s : State A T full h) :=
  run slots leaders business k p ⟨none,.root lo hi⟩ ⟨id,id⟩ (fresh k p lo) s

variable [DecidableEq T] {point : T → V} (loc : Addressing A T full) (rows : GraphRows G point)

def callback : Visitor A T full h := fun x _ p cuts s => NativeColdObservation.visit slots loc rows x p cuts s

theorem physical (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path full t) (old : Saved k p)
    (s : State A T full h) :
    run slots leaders (callback slots loc rows) k p win path old s=NativeCappedProgram.run slots leaders loc rows k p win path old s := by
  induction k generalizing t win s with
  | zero => cases p <;> rfl
  | succ k ih =>
    cases p with
    | inl p => cases p <;> rfl
    | inr group => simp only [run,NativeCappedProgram.run,ih]

theorem root (p : Program G pts h k full) (lo : ℝ) (hi : Cut ℝ) (s : State A T full h) :
    begin slots leaders (callback slots loc rows) p lo hi s=NativeCappedProgram.begin slots leaders loc rows p lo hi s :=
  physical slots leaders loc rows _ _ _ _ _ _

end UndirectedSSSP.NativeCappedKernel
