import NativeOrdinaryTemporalProgram
import NativeCappedMetricProgram

/-! The numeric postorder table used by the ordinary compiler licenses its actual group legs. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryHandleGeometry
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeOrdinaryAddresses (mark)
open NativeOrdinaryService (Seed Ready Session offer)
open NativeCappedCutSpans (Span Window)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option pp.maxSteps 2400
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es))
  (s : Fin n) (j C : Nat) (pos : 0<C) (q : ℝ≥0) (qp : 0<q)
  (light : NativeOrdinarySpanningHeader.Spans es q)

local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "pts" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "wires" => NativeSubatomBusinessRows.wires es conn s j
local notation "graph" => OriginalSSSP.Graph es
local notation "net" => NativeOrdinaryWriters.graph graph (pts).site wires
local notation "tree" => NativeClippedDiscovery.tree es q conn s j C pos qp
local notation "all" => NativeClippedDiscovery.complete es q conn s j C pos qp
local notation "widths" => NativeClippedDiscovery.widths es q conn s j C pos qp
local notation "clock" => (tree).erase mark
local notation "names" => some ∘ (tree).name mark
local notation "slots" => NativeOrdinaryAddresses.slots tree all
local notation "size" => NativeOrdinaryAddresses.h K
local notation "address" => NativeOrdinaryAddresses.address tree all
local notation "start" => NativeSubatomBusinessRows.handle es conn s j (LocalCopies.native s .inward)
local notation "metric" => NativeOrdinaryBoundaryMetric.build es q conn s j C pos qp light
local notation "paths" => (fun a b => ((metric).road a b).leg)
local notation "quote" => (metric).amount
local notation "root" => fun _ : Fin K => (0:Nat)
local notation "port" => NativeOrdinaryWriters.ports root 0 start
local notation "location" => (⟨port,names,address⟩ : NativePhysicalCalendar.Addressing (Fin K) (Fin K) clock)
local notation "writer" => NativeOrdinaryWriters.dispatch graph (pts).site wires root 0 start


local notation "radius" => NativeOrdinaryService.spare es conn s j C pos q qp light
local notation "life" => NativeOrdinaryService.reserve es conn s j C pos q qp light
local notation "code" => NativeOrdinaryService.compile es conn s j C pos q qp light
local notation "session" => Session es conn s j C pos q qp light
local notation "concrete" => NativeOrdinaryWriters.writers graph (pts).site wires root
local notation "origin" => (⟨id,id⟩ : NativeClockPhysical.Path clock clock)


theorem licensed : NativeCappedMetricProgram.Licensed (code).depth (code).program names := by
  let lookup := NativeColdGeometry.read (slots).names
  let view := NativeColdGeometry.build life lookup none 0 0 clock widths
  let bank := NativeColdOffsets.build (NativeColdLeaves.width clock) view.nextNode (NativeColdAuxiliary.root view.view)
  let table := NativeCappedPrepared.packets start radius paths life (slots).names clock widths
  have found : NativeColdBuild.build table life (slots).names clock widths=some code := (Option.some_get _).symm
  change (do let p ← NativeColdBuild.fromView table bank view.nextNode view.view
             pure (⟨view.nextNode,bank.leaders,p⟩ : NativeColdBuild.Prepared _ _ _ clock))=some code at found
  cases seen : NativeColdBuild.fromView table bank view.nextNode view.view with
  | none => simp [seen] at found
  | some pr =>
    rw [seen] at found
    rw [←Option.some.inj found]
    have valid := NativeColdRegistration.registered life lookup none 0 0 clock widths
    have measure := (NativeColdGeometry.measured life lookup none 0 0 clock widths).1
    have ready := NativePacketReady.materialized lookup start radius paths view.view valid
      (n:=view.nextNode) (by simpa using measure.ge)
    have spareEq : radius=NativePhysicalReserveTable.spare paths clock names := by
      funext i
      unfold NativeOrdinaryService.spare NativePhysicalReserveTable.spare NativePhysicalReserveTable.lookup
      rw [NativeOrdinaryService.cell_fees]
    have reserveEq : life=NativePhysicalReserveTable.reserve paths clock names := by
      funext i
      change 2*(radius i:ℝ)=2*(NativePhysicalReserveTable.spare paths clock names i:ℝ)
      rw [spareEq]
    have actual : NativeColdRegistration.Valid lookup (NativePhysicalReserveTable.reserve paths clock names) 0 0 view.view := by
      rw [←reserveEq]
      exact valid
    have prepared : NativePacketReady.Ready lookup start (NativePhysicalReserveTable.spare paths clock names) paths table view.view := by
      rw [←spareEq]
      exact ready
    have numbered (x : MarkTree.Site clock) : lookup (OrderedCuts.rank x)=names x := by
      simpa only [Nat.zero_add] using (NativeOrdinaryAddresses.numbered tree all x).symm
    exact NativeCappedMetricProgram.fromView names paths lookup numbered start table bank view.nextNode view.view actual prepared seen

end UndirectedSSSP.NativeOrdinaryHandleGeometry
