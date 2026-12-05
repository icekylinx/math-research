import NativePhysicalScaleIncome
import NativeQuotedMetricProgram
import NativeQuotedProbeBound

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
  let pr := code
  let τ := tree
  let actual := real
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  let pos := NativeQuotedMemoryService.widths q p D δ ε slot quoted j listed
  let reserve := NativePhysicalReserveTable.reserve (roads) j.original.tree j.original.location.handle
  let spare := NativePhysicalReserveTable.spare (roads) j.original.tree j.original.location.handle
  let packets := NativeQuotedMemoryService.packets q p D δ ε slot quoted j listed
  let read := NativeColdGeometry.read slots.names
  let geom := NativeColdGeometry.build reserve read none 0 0 τ pos
  let bank := NativeColdOffsets.build (NativeColdLeaves.width j.original.tree) geom.nextNode (NativeColdAuxiliary.root geom.view)
  have found : NativeQuotedMemoryService.prepare q p D δ ε slot quoted j listed=some pr := (Option.some_get _).symm
  change (do let v ← NativeColdBuild.fromView packets bank geom.nextNode geom.view
             pure (⟨geom.nextNode,bank.leaders,v⟩ : Prepared _ _ _ τ))=some pr at found
  cases compiled : NativeColdBuild.fromView packets bank geom.nextNode geom.view with
  | none => simp [compiled] at found
  | some v =>
    rw [compiled] at found
    change budget pr.depth pr.program≤_
    rw [←Option.some.inj found]
    have valid := NativeColdRegistration.registered reserve read none 0 0 τ pos
    have measure := (NativeColdGeometry.measured reserve read none 0 0 τ pos).1
    have ready := NativePacketReady.materialized read (L).source spare (roads) geom.view valid
      (n:=geom.nextNode) (by simpa using measure.ge)
    have reserveEq : reserve=NativePhysicalReserveTable.reserve (roads) τ actual :=
      (NativeRetimeReserve.reserve_eq (roads) (NativeQuotedMemoryService.payment q p D δ ε slot quoted j listed) j.original.location.handle).symm
    have spareEq : spare=NativePhysicalReserveTable.spare (roads) τ actual :=
      (NativeRetimeReserve.spare_eq (roads) (NativeQuotedMemoryService.payment q p D δ ε slot quoted j listed) j.original.location.handle).symm
    have numbered (x) : read (OrderedCuts.rank x)=actual x := by
      simpa only [Nat.zero_add] using (NativeQuotedRootRecords.numbered q p D δ ε slot quoted j listed x).symm
    have priced : ∀a∈names τ actual,∀b∈names τ actual,NativePhysicalReserveTree.bill ((roads) a b)=dist a b := by
      rw [show names τ actual=names j.original.tree j.original.location.handle from names_eq q p D δ ε slot quoted j listed]
      intro a ha b hb
      apply NNReal.coe_injective
      exact (NativeCertificateRouter.Quote.priced (quoted a b)).trans (congrArg (fun x : ℝ≥0 => (x:ℝ)) (agrees a ha b hb))
    have funded : Funded dist read (L).source spare (roads) geom.view := by
      rw [spareEq]
      exact NativePhysicalIncomeFunding.funded dist triangle actual (roads) read numbered priced (L).source
        (NativeCappedMetricPlaces.root actual) geom.view (reserveEq ▸ valid)
    have measured := NativePhysicalProgramIncome.fromView read (L).source spare (roads) packets bank geom.nextNode geom.view ready compiled
    have funds := NativePhysicalViewBudget.charge_le dist read (L).source spare (roads) geom.view funded
    have frames := NativePhysicalScaleIncome.view dist read reserve geom.view 0 0 pos valid
    let src := NativeAdjacentRetime.metric (quote) j.original.tree (NativeClockMemory.positive q p D δ ε slot j listed) j.original.location.handle
    have fromSource := NativePhysicalScaleIncome.source (quote) dist read 0 j.original.tree
      (NativeClockMemory.positive q p D δ ε slot j listed) j.original.location.handle
      (fun x => by
        change NativeColdGeometry.read (NativeColdLeaves.names j.original.tree j.original.location.handle) (0+OrderedCuts.rank x)=_
        simpa only [Nat.zero_add] using NativeColdGeometry.physical j.original.tree j.original.location.handle x) agrees
    have assigned := NativePhysicalScaleIncome.assigned dist read none 0 src
      (NativeScaleMass.safe 2 (by decide) src (NativeAdjacentPhysicalPlan.ordered (quote) j.original.tree
        (NativeClockMemory.positive q p D δ ε slot j listed) (NativeQuotedMemoryService.hierarchy q p D δ ε slot j listed) j.original.location.handle)) fromSource
    have shape : NativePhysicalRetime.original src=j.original.tree := NativeAdjacentRetime.shape (quote) j.original.tree
      (NativeClockMemory.positive q p D δ ε slot j listed) j.original.location.handle
    rw [shape] at assigned
    exact measured.le.trans (funds.trans (frames.trans assigned))

include triangle agrees in
theorem failed (before : ClosedPhysicalRoot.Book (Handle q D) (Handle q D)) :
    (NativeQuotedProbeBound.failed q p D δ ε slot quoted j listed before:ℝ)≤
      4*OrderedCuts.rank.lpack j.original.tree+6*allowance q p D δ ε slot quoted j listed :=
  (NativeQuotedProbeBound.root q p D δ ε slot quoted j listed before
    (NativeQuotedMemoryService.normalized_at q p D δ ε slot quoted j listed dist triangle agrees)).trans
    (program q p D δ ε slot quoted j listed dist triangle agrees)

end UndirectedSSSP.NativeQuotedProgramBudget
