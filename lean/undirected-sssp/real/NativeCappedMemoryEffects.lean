import NativeCappedReceiptExecution
import NativeActivePropagation
import NativeEntryRelease
import NativeCappedMemoryChronology

/-! Every real capped callback installs the literal scalar rows issued by
its snapshot. Every strictly earlier exterior receipt write already covers
the raw bank read by the consumer, including writes in incoming roots. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedMemoryEffects
open scoped NNReal
open NativeColdPhysical (State physical)
open NativeClockPhysical (Path)
open NativeColdProgram (Terminal Program Window Saved Loop)
open NativeColdOffers (Handles)
open NativeColdPivot (Directory)
open NativeColdOrder (Service)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativePhysicalCalendar (Addressing)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I M : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {point : T → V} {pts : Anchors A V}
variable {full : MarkTree.Tree ℝ} {h : Nat}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (rows : PhysicalBusiness.GraphRows G point)

structure History (s : NativePhysicalCalendar.State A T full) : Prop where
  issued : NativeActivePropagation.LiteralOffers rows loc s
  reads : NativeEntryRelease.EarlyReads rows s

local notation "valid" => fun (s : State A T full h) => History loc rows (physical s)

omit [DecidableEq A] [DecidableEq T] in
theorem shrink {a b : State A T full h} (drop : NativeCappedKeyDrops.Drops a b) (old : valid a) : valid b := by
  obtain ⟨issued,prior⟩ := old
  change NativeActivePropagation.LiteralOffers rows loc (physical a) at issued
  obtain ⟨hist,serial,writes⟩ := prior
  constructor
  · intro o ho batch member z donor row installed target scalar intended
    change o ∈ b.samples at ho
    change _∈b.store.machine.body.offers
    rw [drop.samples] at ho;rw [drop.book]
    exact issued o ho batch member z donor row installed target scalar intended
  · refine ⟨?_,?_,?_⟩
    · change DirectReceipts.History rows b.store.machine.body
      rw [drop.book];exact hist
    · intro x hx;change x∈b.samples at hx;rw [drop.samples] at hx
      change _<b.store.machine.body.next;rw [drop.book];exact serial x hx
    · intro x hx prod stored
      change x∈b.samples at hx;rw [drop.samples] at hx
      change prod∈b.store.machine.body.samples at stored;rw [drop.book] at stored
      exact writes x hx prod stored

theorem leaf (s : State A T full h) (x : MarkTree.Site full) (p : NativeClockMachine.Parent tag)
    (cuts : MarkTree.Site full → NativeCuts.Cut ℝ) (old : valid s) :
    valid (NativeColdObservation.visit slots loc rows x p cuts s).1 := by
  unfold NativeColdObservation.visit
  cases name : loc.handle x with
  | none => exact old
  | some a =>
    dsimp only
    cases used : s.store.machine.finished a with
    | true => exact old
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      cases chosen : NativeColdObservation.selected p (s.store.machine.key a) with
      | none => exact old
      | some z =>
        let f := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
        change History loc rows (physical (NativeColdPhysical.callback slots loc rows x a cuts f s))
        rw [NativeCappedKeyDrops.callback]
        exact ⟨NativeActivePropagation.commit rows loc x a cuts f _ old.issued,
          NativeEntryRelease.act_earlier loc rows x a cuts f _ old.reads⟩

theorem terminal (p : Terminal t) (win : Window) (path : Path full t) (s : State A T full h) (old : valid s) :
    valid (NativeCappedProgram.terminal slots loc rows p win path s).1 := by
  cases p with
  | quiet => exact old
  | leaf => exact leaf slots loc rows _ _ _ _ old

omit [DecidableEq T] in
theorem frames (gaps : Children G pts m) (d : Directory h m) (services : (f : Frame w) → Service A T full h m M)
    (law : ∀f,NativeColdPreserve.Visits valid (services f)) (fs : List (Frame w)) (s : Loop A T full h m M) (old : valid s.physical) :
    valid (NativeCappedProgram.frames slots leaders gaps d services fs s).physical := by
  induction fs generalizing s with
  | nil => exact old
  | cons f fs ih =>
    apply ih
    exact NativeCappedSweep.preserved (NativeColdForce.step slots leaders gaps d f) d (services f) valid
      (fun r tags state prior => shrink loc rows (NativeCappedKeyDrops.step slots gaps d f leaders r tags state) prior)
      (law f) s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ old

theorem run (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path full t)
    (mem : Saved k p) (s : State A T full h) (old : valid s) : valid (NativeCappedProgram.run slots leaders loc rows k p win path mem s).1 := by
  induction k generalizing t win s with
  | zero => exact terminal slots loc rows p win path s old
  | succ k ih =>
    cases p with
    | inl p => exact terminal slots loc rows p win path s old
    | inr g =>
      rw [NativeCappedProgram.run]
      apply frames slots leaders loc rows
      · intro f i mem state prior;exact ih _ _ _ _ _ prior
      · exact old


theorem job (j : NativeRootForest.Job A T) (book : ClosedPhysicalRoot.Book A T)
    (rows : PhysicalBusiness.GraphRows G point) (input : DirectReceipts.History rows book) (code : Program G pts h k j.tree) :
    let start := NativeColdPhysical.mount slots (j.initial book)
    let out := (NativeCappedProgram.begin slots leaders j.location rows code (j.opening book) (j.cap book) start).1
    History j.location rows (physical out) := by
  intro start out
  apply run slots leaders j.location rows _ code _ _ _ start
  refine ⟨?_,?_⟩
  · intro x hx;cases hx
  · exact ⟨input,(fun _ h => by cases h),(fun _ h => by cases h)⟩

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "code_" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
local notation "task" => fun reserve (j : J) (listed : j∈(L).jobs) =>
  (NativeClockMemory.attach q p D reserve (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) j
    (NativeClockMemory.positive q p D δ ε slot j listed)).original
local notation "out" => fun (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) =>
  (NativeMemoryPhysicalProgram.execute q p D δ ε slot j listed (code_ j listed) book).1

theorem actual (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H)
    (input : DirectReceipts.History (NativeCopiedReceipts.compiled L) book) :
    History j.original.location (NativeCopiedReceipts.compiled L) (physical ((out) j listed book)) :=
  job (NativeColdMount.slots q p D δ ε slot j listed) (code_ j listed).code.leaders ((task) (code_ j listed).geometry.reserve j listed)
    book (NativeCopiedReceipts.compiled L) input (code_ j listed).code.program

end UndirectedSSSP.NativeCappedMemoryEffects
