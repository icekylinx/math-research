import NativeCappedMemoryDeadlines
import NativeCappedWaitingBoundary

/-! An observed leaf cannot cost more than its entry quote. The
ordinary and the inclusive-cap case use the actual pre-service lower
frontier. Physical deliveries and split administration only decrease the
pending key during the root. -/
noncomputable section
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeCappedBootUpper
open scoped NNReal
open NativeColdProgram (Program Window fresh)
open NativeColdPhysical (State physical)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeCappedShape (Shape Own)
open NativeCappedTemporalLayout (Layout)
open NativeCappedProgramRanges (Matches)
open NativeCappedTimelyReceipt (History)
open NativeCappedFrontierFloor (Above)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T → V}
variable (slots : Handles A h) (leaders : Array (Index h))
def Upper (fixed : A→ℝ) (s : State A T full h) : Prop :=
  (∀a,s.store.machine.key a≤fixed a) ∧ ∀x∈s.samples,x.reading.event.key≤fixed x.handle

omit [DecidableEq A] [DecidableEq T] in
theorem admin (fixed : A→ℝ) {s t : State A T full h} (drop : NativeCappedKeyDrops.Drops s t) (truth : Upper fixed s) : Upper fixed t := by
  refine ⟨fun a => (drop.keys a).trans (truth.1 a),?_⟩
  rw [drop.samples];exact truth.2

theorem leaf (loc : Addressing A T full) (rows : PhysicalBusiness.GraphRows G point) (fixed : A→ℝ)
    (x : MarkTree.Site full) (p : NativeClockMachine.Parent tag) (cuts : MarkTree.Site full→NativeCuts.Cut ℝ)
    (s : State A T full h) (prior : Upper fixed s) (lower : ∀a,loc.handle x=some a→Above a p.lo s) :
    Upper fixed (NativeColdObservation.visit slots loc rows x p cuts s).1 := by
  refine ⟨fun a => (NativeCappedWaitingBoundary.callback slots loc rows x a p cuts s).trans (prior.1 a),?_⟩
  unfold NativeColdObservation.visit
  cases handle : loc.handle x with
  | none => exact prior.2
  | some a =>
    dsimp only
    cases done_ : s.store.machine.finished a with
    | true => exact prior.2
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      cases selected : NativeColdObservation.selected p (s.store.machine.key a) with
      | none => exact prior.2
      | some z =>
        intro y used
        rcases List.mem_cons.mp used with rfl|before
        · exact (NativeCappedEvents.timely p _ z (lower a handle done_) selected).trans (prior.1 a)
        · exact prior.2 y before

theorem whole (j : NativeRootForest.Job A T) (rows : PhysicalBusiness.GraphRows G point)
    (book : ClosedPhysicalRoot.Book A T) (p : Program G pts h k j.tree) (shape : Shape slots leaders k p j.location.handle)
    (layout : Layout slots k p j.location.handle) (fit : Matches k p (NativeColdBuild.full h))
    (P : State A T j.tree h→Prop) (law : NativeCappedFrontierDispatch.Business slots j.location.handle j.location.address
      (NativeCappedKernel.callback slots j.location rows) P) (initial : P (NativeColdPhysical.mount slots (j.initial book))) :
    P (NativeCappedProgram.begin slots leaders j.location rows p (j.opening book) (j.cap book) (NativeColdPhysical.mount slots (j.initial book))).1 := by
  let win : Window := ⟨none,.root (j.opening book) (j.cap book)⟩
  let path : NativeClockPhysical.Path j.tree j.tree := ⟨id,id⟩
  let zone := NativeColdBuild.full h
  let state := NativeColdPhysical.mount slots (j.initial book)
  obtain ⟨a,member⟩ := ArchiveRoot.occupied j.handles
  have range := ArchiveRoot.inside j.handles (j.quote book) a member
  have bounded : j.opening book≤(j.cap book).endpoint := range.1.trans range.2
  have due : NativeSchedule.Contains win.2.lo win.2.hi (j.opening book) := ⟨le_rfl,bounded⟩
  have mounted := NativeColdPhysical.first slots (j.initial book)
  have fences := NativeCappedFenceCache.initial k p zone fit (j.opening book) (NativeCappedRoots.whole _)
  have done_ := NativeCappedFrontierExecution.run slots leaders j.location.handle j.location.address _ P law k p zone _ shape layout fit
    win path (fun _ => rfl) (fun _ _ => rfl) (fresh k p (j.opening book)) state (fun _ => False) mounted.2 fences bounded
    (.inl ⟨_,rfl,due,fun _ _ => rfl⟩) (fun a ⟨x,named⟩ _ => (j.initial_key_inside book x a named).1) initial
  rw [←NativeCappedKernel.root]
  exact done_.1

theorem job (j : NativeRootForest.Job A T) (rows : PhysicalBusiness.GraphRows G point) (reg : NativePrices.Registered j.location.ports rows)
    (inj : Function.Injective (fun a => (j.location.ports.template a).address)) (inv : ∀x a,j.location.handle x=some a → j.location.address a=x)
    (book : ClosedPhysicalRoot.Book A T) (p : Program G pts h k j.tree) (shape : Shape slots leaders k p j.location.handle)
    (layout : Layout slots k p j.location.handle) (fit : Matches k p (NativeColdBuild.full h)) :
    Upper (j.quote book) (NativeCappedProgram.begin slots leaders j.location rows p (j.opening book) (j.cap book) (NativeColdPhysical.mount slots (j.initial book))).1 := by
  let P (s : State A T j.tree h) := History j.location (j.opening book) (physical s) ∧ Upper (j.quote book) s
  have law : NativeCappedFrontierDispatch.Business slots j.location.handle j.location.address (NativeCappedKernel.callback slots j.location rows) P :=
    ⟨NativeCappedVisitor.physical slots j.location rows,NativeCappedFenceExecution.physical slots j.location rows,
     NativeCappedFrontierFloor.physical slots j.location rows,inv,fun drop old => ⟨NativeCappedTimelyReceipt.shrink j.location _ drop old.1,admin _ drop old.2⟩,
     fun x _ cmd cuts s old floor => by
       obtain ⟨ok,next⟩ := NativeCappedTimelyReceipt.leaf j.location _ rows reg inj slots x cmd cuts s old.1 floor
       exact ⟨⟨ok,leaf slots j.location rows _ x cmd cuts s old.2 floor⟩,next⟩⟩
  have initial : P (NativeColdPhysical.mount slots (j.initial book)) :=
    ⟨⟨NativeCappedOfferBook.initial j book,(fun _ no => by cases no),(fun _ no => by cases no)⟩,fun _ => le_rfl,fun _ no => by cases no⟩
  exact (whole slots leaders j rows book p shape layout fit P law initial).2

end UndirectedSSSP.NativeCappedBootUpper
