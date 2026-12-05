import NativePacketUnitBills
import NativeAdjacentAllowance
import NativeRetimeMixedService
import NativeRetimeComponentGeometry

/-! Charge the actual purchased front/rear itineraries at their physical units.
A packet has no virtual-bank denominator and its bought fare is at most one
source-tree traversal. A more restrictive source node can be used when its
subtree contains the selected ports. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMixedPacketCharges
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeSoftBodyPacketSites (Packet container tick)
open NativeGraftPacketHosts (host)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeRetimeComponentGeometry (packetRows packet_component packet_group)
open NativeGraftInnerSources (Shape old)
open NativeCertificateRestrictions (Node)
open NativePhysicalReserveTable (subtree embed)
open NativeAdjacentBoundaries (edges)
open NativeReserveMetricBounds (span names)
open NativeCappedForest (ClockTree)
open CompleteNativeGrid (PositiveWidths)
open MarkTree (Site)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0}
  {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)} {d : Directory _ f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "base" => NativeMemoryPhysicalRoutes.quotes q P D
local notation "roads" => NativeMemoryPhysicalRoutes.roads q P D
local notation "H" => NativeMemoryJobs.Handle q D
local notation "src" => fun a : H => old q (NativeMemoryCertificateOrigins.origin out eps a)
local notation "state" => NativeGraftCombinedRoster.state bank
variable (δ η ν : ℝ) (np : 0<ν)
variable (offers : List (Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical))
  (NativeCappedMemory.anchors q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps))))
variable (i : Fin f.roots.size) (packet : Packet (NativeLaneAnchors.tree ν
  (NativeMemoryJobs.oldTrees q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps) δ i.val)))
local notation "X" => NativeMemoryJobs.family q P D δ η ν np
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "node" => container (NativeMemoryJobs.frames q P D δ η ν i.val) packet
local notation "label" => (NativeFiberJobs.handle X T i ∘ embed node)
local notation "fare" => fun x y => (adjacent base (buckets offers) x y).amount
local notation "unit" => (host packet).height
local notation "selected" => packetRows out eps δ η ν i.val (tick packet)
local notation "bought" => NativeAdjacentAllowance.bill fare (subtree node) label

private theorem host_pos {t : ClockTree} (p : Packet t) (pos : PositiveWidths t) : 0<(host p).height := by
  induction p with
  | first | last => exact pos.1
  | left p ih => exact ih pos.2.1
  | right p ih => exact ih pos.2.2

private theorem span_le (xs : List H) :
    (span fare xs:ℝ)≤NativeMemoryInstalledRoutes.bill out eps xs := by
  rw [NativeReserveMetricBounds.zipped]
  rw [NNReal.coe_list_sum]
  simp only [List.map_map,Function.comp_def,NativeMemoryInstalledRoutes.bill]
  apply List.sum_le_sum
  intro e _
  rw [NativeMemoryPhysicalRoutes.priced]
  exact_mod_cast NativeRetimeMixedService.cheaper base (buckets offers) e.1 e.2

theorem covered (r : Fin (NativeGraftCombinedNames.Count q)) (t : Shape q)
    (stored : (state).trees.get r=some t) (u : Node t)
    (inside : ∀a∈selected,src a∈u.tree.leaves) :
    bought≤(2*(u.tree.links.map (fun e => (e.id:ℝ))).sum)/unit := by
  have pos := host_pos packet (NativeLaneAnchors.positive _ np
    ((NativeMemoryJobs.first q P D δ i.val).positive ((D).positive i)))
  have eq (e) (mem : e∈edges (subtree node) label) : unit≤e.1 :=
    (NativePacketUnitBills.actual q P D δ η ν np i packet e mem).ge
  apply (NativeAdjacentBoundaries.uniform fare (subtree node) label unit pos eq).trans
  apply div_le_div_of_nonneg_right _ pos.le
  have stream : names (subtree node) label=selected := NativeMemoryPacketBills.actual out eps δ η ν np i packet
  rw [stream]
  apply (span_le out eps offers _).trans
  rw [packet_group out eps δ η ν i.val (tick packet) t u inside]
  exact NativeMemoryInstalledRoutes.budget out eps r t stored u _

theorem actual :
    ∃r,∃t : Shape q,(state).trees.get r=some t ∧
      bought≤(2*(t.links.map (fun e => (e.id:ℝ))).sum)/unit := by
  obtain ⟨r,t,read,inside⟩ := packet_component out eps δ η ν i (tick packet)
  exact ⟨r,t,read,covered out eps δ η ν np offers i packet r t read .root inside⟩

end UndirectedSSSP.NativeMixedPacketCharges
