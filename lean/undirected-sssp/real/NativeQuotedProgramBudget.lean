import NativeMixedRootIncome

/-! The actual compiled per-root failed-probe budget is bounded by its
own normalized scale allowance. No compiled-income premise is supplied:
the proof reads the actual packets, postorder radii and named prefixes. -/
noncomputable section
set_option maxHeartbeats 2400000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeQuotedProgramBudget
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeReserveMetricBounds (names)
open NativeCappedRecursiveCredit (budget)
open NativeColdBuild (Prepared)
open NativeColdRegistration (Valid)
open NativePhysicalViewBudget (Funded)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
variable (quoted : ∀a b : Handle q D,NativeCertificateRouter.Quote
  (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D) a b)
variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)
  (listed : j∈(NativeMemoryRegistration.raw q p D δ ε slot).jobs)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "roads" => fun a b => (quoted a b).leg
local notation "quote" => fun a b => (quoted a b).amount
local notation "tree" => NativeQuotedMemoryService.tree q p D δ ε slot quoted j listed
local notation "real" => (NativeQuotedMemoryService.location q p D δ ε slot quoted j listed).handle
local notation "code" => NativeQuotedMemoryService.compile q p D δ ε slot quoted j listed

def allowance : ℝ := NativeScaleClocks.allowance none (NativeScaleMass.native 2 (by decide)
  (NativeAdjacentRetime.metric (quote) j.original.tree (NativeClockMemory.positive q p D δ ε slot j listed)
    j.original.location.handle))

theorem names_eq : names (tree) (real)=names j.original.tree j.original.location.handle := by
  let read := NativeColdGeometry.read (NativeColdMount.slots q p D δ ε slot j listed).names
  have numbered (x) : (real) x=read (0+OrderedCuts.rank x) := NativeQuotedRootRecords.numbered q p D δ ε slot quoted j listed x
  have old (x) : read (0+OrderedCuts.rank x)=j.original.location.handle x := by
    change NativeColdGeometry.read (NativeColdLeaves.names j.original.tree j.original.location.handle) (0+OrderedCuts.rank x)=_
    simpa only [Nat.zero_add] using NativeColdGeometry.physical j.original.tree j.original.location.handle x
  calc
    _=names (tree) (fun x => read (0+OrderedCuts.rank x)) := congrArg (names (tree)) (funext numbered)
    _=names j.original.tree (fun x => read (0+OrderedCuts.rank x)) :=
      NativePhysicalScaleIncome.read_names (NativeQuotedMemoryService.payment q p D δ ε slot quoted j listed) read 0
    _=_ := congrArg (names j.original.tree) (funext old)

variable (dist : Handle q D→Handle q D→ℝ≥0)
variable (triangle : ∀a b c,dist a c≤dist a b+dist b c)
variable (agrees : NativeAdjacentPhysicalPlan.Agrees (fun a b => (quoted a b).amount) dist j.original.tree j.original.location.handle)

include triangle agrees in
theorem program : budget (code).depth (code).program≤
    4*OrderedCuts.rank.lpack j.original.tree+6*allowance q p D δ ε slot quoted j listed := by
  apply NativeMixedRootIncome.program quoted dist triangle j.original.tree (NativeClockMemory.positive q p D δ ε slot j listed)
    (NativeQuotedMemoryService.hierarchy q p D δ ε slot j listed) j.original.location.handle (L).source agrees
  exact (Option.some_get _).symm

include triangle agrees in
theorem failed (before : ClosedPhysicalRoot.Book (Handle q D) (Handle q D)) :
    (NativeQuotedProbeBound.failed q p D δ ε slot quoted j listed before:ℝ)≤
      4*OrderedCuts.rank.lpack j.original.tree+6*allowance q p D δ ε slot quoted j listed :=
  (NativeQuotedProbeBound.root q p D δ ε slot quoted j listed before
    (NativeQuotedMemoryService.normalized_at q p D δ ε slot quoted j listed dist triangle agrees)).trans
    (program q p D δ ε slot quoted j listed dist triangle agrees)

end UndirectedSSSP.NativeQuotedProgramBudget
