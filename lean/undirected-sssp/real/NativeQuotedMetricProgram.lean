import NativeRetimeReserve
import NativeQuotedRootCalendar
import NativeCappedMetricProgram

/-! Explicit per-job certified route quotes.

 The same normalized program used by the final root agenda has genuine
original-graph paths for every reserve and child-to-anchor leg. -/
noncomputable section
set_option maxHeartbeats 2200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeQuotedMetricProgram
open scoped NNReal
open NativeCappedMetricProgram (Licensed fromView)
open NativeColdBuild (Prepared)
open NativeColdRegistration (Valid)
open NativePacketReady (Ready)
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
variable (quoted : ∀a b : Handle q D, NativeCertificateRouter.Quote
  (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D) a b)
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "streets" => (fun a b => (quoted a b).leg)

theorem actual (j : J) (listed : j∈(L).jobs) :
    let program := NativeQuotedMemoryService.compile q p D δ ε slot quoted j listed
    Licensed program.depth program.program (NativeQuotedMemoryService.location q p D δ ε slot quoted j listed).handle := by
  intro program
  let tree := NativeQuotedMemoryService.tree q p D δ ε slot quoted j listed
  let real := (NativeQuotedMemoryService.location q p D δ ε slot quoted j listed).handle
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  let widths := NativeQuotedMemoryService.widths q p D δ ε slot quoted j listed
  let rad := NativePhysicalReserveTable.reserve streets j.original.tree j.original.location.handle
  let spare := NativePhysicalReserveTable.spare streets j.original.tree j.original.location.handle
  let packets := NativeQuotedMemoryService.packets q p D δ ε slot quoted j listed
  let lookup := NativeColdGeometry.read slots.names
  let view := NativeColdGeometry.build rad lookup none 0 0 tree widths
  let bank := NativeColdOffsets.build (NativeColdLeaves.width j.original.tree) view.nextNode (NativeColdAuxiliary.root view.view)
  have found : NativeQuotedMemoryService.prepare q p D δ ε slot quoted j listed=some program := (Option.some_get _).symm
  change (do let p ← NativeColdBuild.fromView packets bank view.nextNode view.view
             pure (⟨view.nextNode,bank.leaders,p⟩ : Prepared _ _ _ tree))=some program at found
  cases seen : NativeColdBuild.fromView packets bank view.nextNode view.view with
  | none => simp [seen] at found
  | some pr =>
    rw [seen] at found
    rw [←Option.some.inj found]
    have valid := NativeColdRegistration.registered rad lookup none 0 0 tree widths
    have measure := (NativeColdGeometry.measured rad lookup none 0 0 tree widths).1
    have ready := NativePacketReady.materialized lookup (L).source spare streets view.view valid (n:=view.nextNode) (by simpa using measure.ge)
    have reserveEq : rad=NativePhysicalReserveTable.reserve streets tree real :=
      (NativeRetimeReserve.reserve_eq streets (NativeQuotedMemoryService.payment q p D δ ε slot quoted j listed) j.original.location.handle).symm
    have physical : Valid lookup (NativePhysicalReserveTable.reserve streets tree real) 0 0 view.view := by
      rw [←reserveEq]
      exact valid
    have spareEq : spare=NativePhysicalReserveTable.spare streets tree real :=
      (NativeRetimeReserve.spare_eq streets (NativeQuotedMemoryService.payment q p D δ ε slot quoted j listed) j.original.location.handle).symm
    have physicalReady : Ready lookup (L).source (NativePhysicalReserveTable.spare streets tree real)
        streets packets view.view := by
      rw [←spareEq]
      exact ready
    exact fromView real streets lookup (fun x => by simpa only [Nat.zero_add] using (NativeQuotedRootRecords.numbered q p D δ ε slot quoted j listed x).symm) (L).source packets bank view.nextNode view.view physical physicalReady seen


end UndirectedSSSP.NativeQuotedMetricProgram
