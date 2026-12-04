import NativeCappedLeafEffects
import NativeCappedKernel

/-! Terminal laws shared by the physical calendar and ordinary
minimum-relaxation visitors. An emitted callback and a terminal
retry have different effects on the saved frontier. The physical
business visitor meets the laws on its literal machine state. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedVisitor

open scoped NNReal
open NativeCappedKernel (Visitor)
open NativeColdProgram (Program Terminal Saved Window fee Loop)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeClockPhysical (Path)
open NativeClockMachine (Parent Frame)
open NativeColdOrder (Service)
open NativeSplitBlocks (Index)
open NativeClockGaps (Anchors)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
open MarkTree (Site)
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

structure Law (name : Site g → Option A) (visitor : Visitor A T g h) : Prop where
  outside : ∀x {tag} (p : Parent tag) cuts s a,name x≠some a →
    (visitor x p cuts s).1.store.machine.finished a=s.store.machine.finished a
  retired : ∀x {tag} (p : Parent tag) cuts s,(visitor x p cuts s).2=none →
    ∀a,name x=some a → (visitor x p cuts s).1.store.machine.finished a=true
  forced : ∀x {tag} (p : Parent tag) cuts s,(NativeColdObservation.limit p).isSome →
    (visitor x p cuts s).2=none

variable [DecidableEq A] (slots : Handles A h) (leaders : Array (Index h))

theorem physical [DecidableEq T] {point : T → V} (loc : Addressing A T g) (rows : GraphRows G point) :
    Law loc.handle (NativeCappedKernel.callback slots loc rows) := by
  constructor
  · intro x tag p cuts s a away
    rw [NativeCappedKernel.callback,NativeCappedLeafEffects.observation]
    simp [beq_false_of_ne away]
  · intro x tag p cuts s yes a name
    change (NativeColdObservation.visit slots loc rows x p cuts s).2=none at yes
    rw [NativeCappedKernel.callback,NativeCappedLeafEffects.observation,name,yes];simp
  · intro x tag p cuts s done_
    exact (NativeCappedLeafEffects.forced slots loc rows x p done_ cuts s).1

variable (name : Site full → Option A) (visitor : Visitor A T full h) (law : Law name visitor)
include law

omit [DecidableEq A] in
private theorem terminal (p : Terminal t) (win : Window) (path : Path full t) (s : State A T full h) (a : A)
    (away : ∀x,name (path.embed x)≠some a) :
    (NativeCappedKernel.terminal visitor p win path s).1.store.machine.finished a=s.store.machine.finished a := by
  cases p with
  | quiet => rfl
  | leaf b => exact law.outside _ _ _ (fee s 1) a (away _)

omit law in
private theorem frames (gaps : NativeGapRelease.Children G pts m) (d : NativeColdPivot.Directory h m)
    (visits : (f : Frame w) → Service A T full h m M) (fs : List (Frame w)) (a : A) (value : Bool)
    (keep : ∀f∈fs,NativeColdPreserve.Visits (fun s => s.store.machine.finished a=value) (visits f))
    (s : Loop A T full h m M) (old : s.physical.store.machine.finished a=value) :
    (NativeCappedProgram.frames slots leaders gaps d visits fs s).physical.store.machine.finished a=value := by
  induction fs generalizing s with
  | nil => exact old
  | cons f fs ih =>
    apply ih (fun p mem => keep p (List.mem_cons_of_mem f mem))
    apply NativeCappedSweep.preserved (NativeColdForce.step slots leaders gaps d f) d (visits f)
      (fun v => v.store.machine.finished a=value) _ (keep f List.mem_cons_self) s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ old
    intro r tags state good
    exact (congrFun (NativeCappedMarks.actual slots gaps d f leaders r tags state).1 a).trans good

theorem confined (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path full t) (cache : Saved k p)
    (s : State A T full h) (a : A) (away : ∀x,name (path.embed x)≠some a) :
    (NativeCappedKernel.run slots leaders visitor k p win path cache s).1.store.machine.finished a=s.store.machine.finished a := by
  induction k generalizing t win s with
  | zero => exact terminal name visitor law p win path s a away
  | succ k ih =>
    cases p with
    | inl p => exact terminal name visitor law p win path s a away
    | inr g =>
      rw [NativeCappedKernel.run]
      apply frames slots leaders
      · intro f _ i mem live prior
        apply Eq.trans _ prior
        apply ih
        intro x;obtain ⟨y,eq⟩ := NativeCappedLeafEffects.descend f (g.route mem.1) path x
        rw [eq];exact away y
      · rfl

end UndirectedSSSP.NativeCappedVisitor
