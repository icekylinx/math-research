import NativeSoftBodyStampedSweep
import NativeSoftBodyResidentClock

/-! The first parent floor travels in the actual native hot child memo.
Fresh pivots start with an empty header. A later hot call receives the
header returned by the preceding invocation at the same list slot. The
erasure traversals below occur solely in the refinement proof. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyStampedProgram
open scoped NNReal
open NativeClockMachine (Frame Parent)
open NativeClockPhysical (Path)
open NativeColdGeometry (Tree)
open NativeColdPhysical (State)
open NativeColdProgram (Program Local Loop Window fee retain)
open NativeColdOrder (Service)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativeCappedKernel (Visitor)
open NativeSoftBodyWarmOpenings (Header remember)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

structure LocalMemo (h m : Nat) (M : Type) where
  localState : Local h m M
  header : Option Header

def Saved : (k : Nat) → {t : Tree} → Program G pts h k t → Type
  | 0,_,_ => Unit
  | _+1,_,.inl _ => Unit
  | k+1,_,.inr g => LocalMemo h g.count ((i : Fin (g.count+1)) × Saved k (g.child i))

def fresh : (k : Nat) → {t : Tree} → (p : Program G pts h k t) → ℝ → Saved k p
  | 0,_,_,_ => ()
  | _+1,_,.inl _,_ => ()
  | _+1,_,.inr g,z => ⟨⟨z,none,Vector.replicate (g.count+1) false,[.cold g.range]⟩,none⟩

def erase : (k : Nat) → {t : Tree} → (p : Program G pts h k t) → Saved k p → NativeColdProgram.Saved k p
  | 0,_,_,_ => ()
  | _+1,_,.inl _,_ => ()
  | k+1,_,.inr g,s =>
    let drop := fun (a : (i : Fin (g.count+1)) × Saved k (g.child i)) => Sigma.mk (β:=fun i => NativeColdProgram.Saved k (g.child i)) a.1 (erase k _ a.2)
    let out := s.localState
    ⟨out.first,out.cursor,out.opened,out.items.map (NativeSoftBodyStampedSweep.item drop)⟩

theorem initial (k : Nat) {t : Tree} (p : Program G pts h k t) (z : ℝ) :
    erase k p (fresh k p z)=NativeColdProgram.fresh k p z := by
  cases k with
  | zero => rfl
  | succ k => cases p <;> rfl

variable [DecidableEq A] (slots : Handles A h) (leaders : Array (Index h)) (business : Visitor A T full h)

def run : (k : Nat) → {t : Tree} → (p : Program G pts h k t) → Window → Path full t →
    Saved k p → State A T full h → State A T full h × Option (Saved k p)
  | 0,_,p,win,path,_,s => NativeCappedKernel.terminal business p win path s
  | _+1,_,.inl p,win,path,_,s => NativeCappedKernel.terminal business p win path s
  | k+1,_,.inr g,win,path,held,s =>
    let old := held.localState
    let latest := NativeCappedProgram.refresh g.range old.cursor old.first win.2.lo s
    let visit := NativeClockMachine.enter g.width g.positive g.reserve win.2 old.cursor (fun _ => some latest.1)
    let page := remember held.header win.2 visit
    let serve : (f : Frame g.width) → Service A T full h g.count ((i : Fin (g.count+1)) × Saved k (g.child i)) := fun f =>
      ⟨fun p => ⟨p.index,fresh k (g.child p.index) p.key⟩,fun _ v live =>
        let out := run k (g.child v.1) ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (g.route v.1) path) v.2 live
        (out.1,out.2.map (fun m => ⟨v.1,m⟩))⟩
    let start := fee s (1+latest.2+visit.tested+visit.setup+visit.probes)
    let end_ := NativeCappedProgram.frames slots leaders g.gaps g.directory serve visit.frames ⟨start,old.opened,old.items⟩
    let saved : LocalMemo h g.count _ := ⟨⟨latest.1,visit.saved,end_.opened,end_.items⟩,page⟩
    (end_.physical,if retain visit.saved then some saved else none)

/-- Every native physical field, including the fee counters and samples,
is identical. The extra first-floor cell changes none of the selected
probes or warm child handoffs. -/
theorem exact (k : Nat) {t : Tree} (p : Program G pts h k t) (win : Window) (path : Path full t)
    (mem : Saved k p) (s : State A T full h) :
    Prod.map id (Option.map (erase k p)) (run slots leaders business k p win path mem s)=
      NativeCappedKernel.run slots leaders business k p win path (erase k p mem) s := by
  induction k generalizing t win s with
  | zero =>
    apply Prod.ext
    · rfl
    change (NativeCappedKernel.terminal business p win path s).2.map (fun _ : Unit => ())=(NativeCappedKernel.terminal business p win path s).2
    cases (NativeCappedKernel.terminal business p win path s).2 <;> rfl
  | succ k ih =>
    cases p with
    | inl term =>
      apply Prod.ext
      · rfl
      change (NativeCappedKernel.terminal business term win path s).2.map (fun _ : Unit => ())=(NativeCappedKernel.terminal business term win path s).2
      cases (NativeCappedKernel.terminal business term win path s).2 <;> rfl
    | inr g =>
      let old := mem.localState
      let latest := NativeCappedProgram.refresh g.range old.cursor old.first win.2.lo s
      let visit := NativeClockMachine.enter g.width g.positive g.reserve win.2 old.cursor (fun _ => some latest.1)
      let stamp (a : (i : Fin (g.count+1)) × Saved k (g.child i)) := Sigma.mk (β:=fun i => NativeColdProgram.Saved k (g.child i)) a.1 (erase k _ a.2)
      let service : (f : Frame g.width) → Service A T full h g.count ((i : Fin (g.count+1)) × Saved k (g.child i)) := fun f =>
        ⟨fun p => ⟨p.index,fresh k (g.child p.index) p.key⟩,fun _ v live =>
          let out := run slots leaders business k (g.child v.1) ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (g.route v.1) path) v.2 live
          (out.1,out.2.map (fun m => ⟨v.1,m⟩))⟩
      let native := NativeCappedChildService.dispatch slots leaders g business path
      have project (f) : NativeSoftBodyStampedSweep.Projects stamp (service f) (native f) := by
        refine ⟨fun p => congrArg (Sigma.mk p.index) (initial k (g.child p.index) p.key),?_⟩
        rintro i ⟨j,m⟩ live
        have child := ih (g.child j) ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (g.route j) path) m live
        simp only [native,service,NativeCappedChildService.dispatch,stamp]
        rw [←child]
        cases run slots leaders business k (g.child j) _ _ m live with
        | mk phys cache => cases cache <;> rfl
      let initial : Loop A T full h g.count _ := ⟨fee s (1+latest.2+visit.tested+visit.setup+visit.probes),old.opened,old.items⟩
      let actual := NativeCappedProgram.frames slots leaders g.gaps g.directory service visit.frames initial
      let plain := NativeCappedProgram.frames slots leaders g.gaps g.directory native visit.frames (NativeSoftBodyStampedSweep.loop stamp initial)
      have same : NativeSoftBodyStampedSweep.loop stamp actual=plain :=
        NativeSoftBodyStampedSweep.frames stamp g.directory slots leaders g.gaps service native project _ initial
      have phys := congrArg Loop.physical same
      have opens := congrArg Loop.opened same
      have items := congrArg Loop.items same
      change actual.physical=plain.physical at phys
      change actual.opened=plain.opened at opens
      change actual.items.map _=plain.items at items
      apply Prod.ext phys
      change (if retain visit.saved then some _ else none).map _=if retain visit.saved then some _ else none
      split
      · exact congrArg some (congrArg₂ (NativeColdProgram.Local.mk latest.1 visit.saved) opens items)
      · rfl

end UndirectedSSSP.NativeSoftBodyStampedProgram
