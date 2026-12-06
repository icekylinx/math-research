import NativeCappedReceipts
import NativeCappedRoots

/-! Full recursive offer propagation: each ordinary or cap-forced
physical sample carries the receiving handle's actual pending price,
bounded by every earlier addressed scalar in the final book. -/

noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedReceiptExecution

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
open NativeCappedReceipts (History)
open OriginalOutput (Graph)
variable {A T V I M : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {point : T → V} {pts : Anchors A V}
variable {full : MarkTree.Tree ℝ} {h : Nat}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (rows : PhysicalBusiness.GraphRows G point)
variable (reg : NativePrices.Registered loc.ports rows) (inj : Function.Injective (fun a => (loc.ports.template a).address)) (opening : ℝ)
local notation "valid" => fun (s : State A T full h) => History loc opening (physical s)

include reg inj in
theorem terminal (p : Terminal t) (win : Window) (path : Path full t) (s : State A T full h) (old : valid s) :
    valid (NativeCappedProgram.terminal slots loc rows p win path s).1 := by
  cases p with
  | quiet => exact old
  | leaf => exact NativeCappedReceipts.leaf loc opening rows reg inj slots _ _ _ _ old

omit [DecidableEq T] in
theorem frames (gaps : Children G pts m) (d : Directory h m) (services : (f : Frame w) → Service A T full h m M)
    (law : ∀f,NativeColdPreserve.Visits valid (services f)) (fs : List (Frame w)) (s : Loop A T full h m M) (old : valid s.physical) :
    valid (NativeCappedProgram.frames slots leaders gaps d services fs s).physical := by
  induction fs generalizing s with
  | nil => exact old
  | cons f fs ih =>
    apply ih
    exact NativeCappedSweep.preserved (NativeColdForce.step slots leaders gaps d f) d (services f) valid
      (fun r tags state prior => NativeCappedReceipts.shrink loc opening (NativeCappedKeyDrops.step slots gaps d f leaders r tags state) prior)
      (law f) s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ old

include reg inj in
theorem run (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path full t)
    (mem : Saved k p) (s : State A T full h) (old : valid s) : valid (NativeCappedProgram.run slots leaders loc rows k p win path mem s).1 := by
  induction k generalizing t win s with
  | zero => exact terminal slots loc rows reg inj opening p win path s old
  | succ k ih =>
    cases p with
    | inl p => exact terminal slots loc rows reg inj opening p win path s old
    | inr g =>
      rw [NativeCappedProgram.run]
      apply frames slots leaders loc opening
      · intro f i mem state prior;exact ih _ _ _ _ _ prior
      · exact old

theorem job (job : NativeRootForest.Job A T) (book : ClosedPhysicalRoot.Book A T)
    (rows : PhysicalBusiness.GraphRows G point) (reg : NativePrices.Registered job.location.ports rows)
    (inj : Function.Injective (fun a => (job.location.ports.template a).address)) (code : Program G pts h k job.tree) :
    let start := NativeColdPhysical.mount slots (job.initial book)
    let out := (NativeCappedProgram.begin slots leaders job.location rows code (job.opening book) (job.cap book) start).1
    History job.location (job.opening book) (physical out) := by
  intro start out
  exact run slots leaders job.location rows reg inj (job.opening book) _ code _ _ _ start
    ⟨NativeCappedOfferBook.initial job book,fun _ missing => by cases missing⟩

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

theorem memory (j : J) (listed : j∈(L).jobs) (reserve : Nat → ℝ) (book : ClosedPhysicalRoot.Book H H)
    (code : NativeColdBuild.Prepared (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D)
      (NativeColdLeaves.width j.original.tree) j.original.tree) :
    let widths := NativeClockMemory.positive q p D δ ε slot j listed
    let task := (NativeClockMemory.attach q p D reserve (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) j widths).original
    let out := (NativeCappedMemory.execute q p D δ ε slot j listed reserve book code).1
    History j.original.location (task.opening book) (physical out) := by
  intro widths task out
  have inj : Function.Injective (fun a => (j.original.location.ports.template a).address) := by
    intro a b same
    change (j.original.location.ports.template a).address=(j.original.location.ports.template b).address at same
    rw [(L).templates j listed a,(L).templates j listed b] at same
    exact NativeCopiedRows.Copy.index_injective (Fin.ext same)
  exact job (NativeColdMount.slots q p D δ ε slot j listed) code.leaders task book (NativeCopiedReceipts.compiled L)
    (NativeCappedStart.registered q p D δ ε slot j listed) inj code.program

end UndirectedSSSP.NativeCappedReceiptExecution
