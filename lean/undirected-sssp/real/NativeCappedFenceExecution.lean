import NativeCappedFenceCache
import NativeCappedKernel
import NativeCappedRoots

/-! The real cold kernel maintains the exact split partition throughout
arbitrarily nested, paused and resumed child services. The only
terminal interface is preservation of its own incoming fence mask,
verified directly for ordinary physical callbacks. -/

noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeCappedFenceExecution

open scoped NNReal
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdProgram (Program Terminal Saved Window fresh fee)
open NativeColdOrder (Service)
open NativeColdIntervals (Range)
open NativeClockMachine (Parent Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativeCappedFenceSweep (Bank Protect)
open NativeCappedFenceCache (data nested)
open NativeCappedKernel (Visitor)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (business : Visitor A T full h)

def Preserves := ∀x {tag} (p : Parent tag) cuts state mask,Bank slots state mask → Bank slots (business x p cuts state).1 mask

variable (law : Preserves slots business)
include law in
omit [DecidableEq A] in
theorem terminal (p : Terminal t) (win : Window) (path : Path full t) (s : State A T full h) {cuts : Index h → Prop}
    (old : Bank slots s cuts) : Bank slots (NativeCappedKernel.terminal business p win path s).1 cuts := by
  cases p with
  | quiet => exact old
  | leaf b => exact law _ _ _ _ _ old

def Answer (k : Nat) {t} (p : Program G pts h k t) (scope : Range h) (before : Index h → Prop)
    (out : State A T full h × Option (Saved k p)) :=
  ∃next,Bank slots out.1 next ∧ Protect scope.first.val (scope.last.val+1) before next ∧
    ∀mem,out.2=some mem → (data k p mem).Current scope next

include law in
theorem run (k : Nat) {t} (p : Program G pts h k t) (scope : Range h) (fits : NativeCappedProgramRanges.Matches k p scope)
    (win : Window) (path : Path full t) (mem : Saved k p) (s : State A T full h) (cuts : Index h → Prop)
    (ok : Bank slots s cuts) (input : (data k p mem).Current scope cuts) :
    Answer slots k p scope cuts (NativeCappedKernel.run slots leaders business k p win path mem s) := by
  induction k generalizing t scope win s cuts with
  | zero => exact ⟨cuts,terminal slots business law p win path s ok,fun _ _ e => e,fun _ _ => ⟨trivial,by simp [data]⟩⟩
  | succ k ih =>
    cases p with
    | inl p => exact ⟨cuts,terminal slots business law p win path s ok,fun _ _ e => e,fun _ _ => ⟨trivial,by simp [data]⟩⟩
    | inr g =>
      obtain ⟨rfl,matching⟩ := fits
      let need := nested g (fun i => data k (g.child i))
      let latest := NativeCappedProgram.refresh g.range mem.cursor mem.first win.2.lo s
      let visit := NativeClockMachine.enter g.width g.positive g.reserve win.2 mem.cursor (fun _ => some latest.1)
      let services (f : Frame g.width) : Service A T full h g.count (NativeCappedFenceCache.Memo g) :=
        ⟨fun pivot => ⟨pivot.index,fresh k (g.child pivot.index) pivot.key⟩,
         fun _ resident state =>
           let q := NativeCappedKernel.run slots leaders business k (g.child resident.1) ⟨_,.localCell f⟩
             (NativeColdTerminal.descend f (g.route resident.1) path) resident.2 state
           (q.1,q.2.map (fun cache => ⟨resident.1,cache⟩))⟩
      have laws (f : Frame g.width) : NativeCappedFenceFrame.Local slots g.directory need f (services f) := by
        have sub (i : Fin (g.count+1)) (piece : Saved k (g.child i)) (state : State A T full h) (mask : Index h → Prop)
            (bank : Bank slots state mask) (ready : (data k (g.child i) piece).Current (g.directory.bounds.get i) mask) :
            NativeCappedFenceSweep.Visit slots g.directory need (services f) i ⟨i,piece⟩ state mask := by
          let cmd : Window := ⟨_,.localCell f⟩
          let path_ := NativeColdTerminal.descend f (g.route i) path
          let q := NativeCappedKernel.run slots leaders business k (g.child i) cmd path_ piece state
          obtain ⟨next,good,keep,ret⟩ := ih (g.child i) _ (matching i) cmd path_ piece state mask bank ready
          refine ⟨next,good,keep,?_⟩
          intro memo stored
          change q.2.map (fun a => (⟨i,a⟩ : NativeCappedFenceCache.Memo g))=some memo at stored
          obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp stored
          exact (NativeCappedFenceCache.hot ..).mpr ⟨rfl,ret old found⟩
        constructor
        · intro p state mask bank active
          exact sub p.index _ state mask bank (NativeCappedFenceCache.initial k _ _ (matching p.index) p.key active)
        · intro i resident state mask bank active
          obtain ⟨j,piece⟩ := resident
          obtain ⟨rfl,good⟩ := (NativeCappedFenceCache.hot ..).mp active
          exact sub j piece state mask bank good
      let start := fee s (1+latest.2+visit.tested+visit.setup+visit.probes)
      let prior : NativeColdProgram.Loop A T full h g.count (NativeCappedFenceCache.Memo g) := ⟨start,mem.opened,mem.items⟩
      let finish := NativeCappedProgram.frames slots leaders g.gaps g.directory services visit.frames prior
      have ready := (NativeCappedFenceCache.flattened g.directory need g.range mem.items cuts).mp input
      obtain ⟨next,formed,keep,stored⟩ := NativeCappedFenceFrames.frames slots leaders g.gaps g.directory need g.range services
        visit.frames (fun f _ => laws f) prior cuts ok ready
      refine ⟨next,formed,keep,?_⟩
      intro saved kept
      let cache : NativeColdProgram.Local h g.count _ := ⟨latest.1,visit.saved,finish.opened,finish.items⟩
      change (if NativeColdProgram.retain visit.saved then some cache else none)=some saved at kept
      split at kept
      · obtain rfl := Option.some.inj kept
        exact (NativeCappedFenceCache.flattened g.directory need g.range finish.items next).mpr stored
      · contradiction

omit law in
theorem physical [DecidableEq T] {point : T → V} (loc : Addressing A T full) (rows : GraphRows G point) :
    Preserves slots (NativeCappedKernel.callback slots loc rows) := by
  intro x tag p cuts s mask bank
  unfold NativeCappedKernel.callback NativeColdObservation.visit
  cases name : loc.handle x with
  | none => exact bank
  | some a =>
    cases used : s.store.machine.finished a with
    | true => simp [used];exact bank
    | false =>
      simp only [used,Bool.false_eq_true,↓reduceIte]
      cases selected : NativeColdObservation.selected p (s.store.machine.key a) with
      | none => exact bank
      | some z =>
        have saved := (NativeColdPhysical.executed slots loc rows x a cuts
          (ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next) s bank.1 bank.2).2
        exact ⟨saved.1,saved.2.1⟩

end UndirectedSSSP.NativeCappedFenceExecution
