import NativeSoftBodyPacketTraversal
import NativeMemoryInstalledRoutes
import NativeAdjacentBoundaries

/-! The real physical first/rear packet has the exact certificate-ordered
name stream.  Once its source container is identified, its whole adjacent
bill is paid once by that container's retained physical edges, including
repeated source names and silent physical padding. -/

noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryPacketBills
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeCertificateRestrictions (Node)
open NativeSoftBodyPacketSites (Packet container tick)
open NativePhysicalReserveTable (subtree embed)
open NativeReserveMetricBounds (names span)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε} {f : Forest b} {d : Directory b f} {fees : Fees q ε}
variable (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "H" => NativeMemoryJobs.Handle q D
local notation "src" => fun a : H => NativeGraftInnerSources.old q (NativeMemoryCertificateOrigins.origin out eps a)
variable (δ η ν : ℝ) (np : 0<ν) (i : Fin (out.forest eps).count)
  (packet : Packet (NativeLaneAnchors.tree ν (NativeMemoryJobs.oldTrees q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps) δ i.val)))
local notation "X" => NativeMemoryJobs.family q P D δ η ν np
local notation "frame" => NativeMemoryJobs.frames q P D δ η ν
local notation "node" => container (frame i.val) packet
local notation "label" => fun z => NativeFiberJobs.handle X T i (embed node z)
local notation "keep" => NativeSoftBodyPacketRoster.selected q P D δ η ν i.val (tick packet)
local notation "real" => (NativeMemoryJobs.physicalRoster q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps)).filter (fun a => a.role.role.real)

theorem actual : names (subtree node) label=(real).filter keep :=
  NativeSoftBodyPacketTraversal.actual q P D δ η ν np i packet

theorem selected (t : NativeGraftInnerSources.Shape q) (u : Node t)
    (inside : ∀a∈((NativeMemoryJobs.physicalRoster q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps)).filter (fun a => a.role.role.real)).filter
      (NativeSoftBodyPacketRoster.selected q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps) δ η ν i.val (tick packet)),NativeGraftInnerSources.old q (NativeMemoryCertificateOrigins.origin out eps a)∈u.tree.leaves) :
    names (subtree node) label=NativeMemoryCertificateGroups.group out eps t u keep := by
  rw [actual,NativeMemoryCertificateGroups.group,NativeSoftBodyRosterUnique.real_stream]
  conv_rhs => rw [List.filter_filter]
  apply List.filter_congr
  intro a listed
  by_cases yes : keep a=true
  · have member := inside a (List.mem_filter.mpr ⟨listed,yes⟩)
    simp only [yes,decide_eq_true member,Bool.and_true]
  · have no : keep a=false := Bool.eq_false_iff.mpr yes
    simp only [no,Bool.false_and]

variable (root : Fin (NativeGraftCombinedNames.Count q)) (t : NativeGraftInnerSources.Shape q)
  (stored : (NativeGraftCombinedRoster.state b).trees.get root=some t) (u : Node t)
  (inside : ∀a∈((NativeMemoryJobs.physicalRoster q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps)).filter (fun a => a.role.role.real)).filter
    (NativeSoftBodyPacketRoster.selected q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps) δ η ν i.val (tick packet)),
      NativeGraftInnerSources.old q (NativeMemoryCertificateOrigins.origin out eps a)∈u.tree.leaves)

include stored inside in
theorem budget :
    (span (NativeMemoryCertificateGroups.query out eps) (names (subtree node) label):ℝ)≤
      2*(u.tree.links.map (fun e => (e.id:ℝ))).sum := by
  rw [selected out eps δ η ν np i packet t u inside]
  rw [NativeReserveMetricBounds.zipped]
  have sum_real {A : Type} (cost : A→ℝ≥0) (xs : List A) :
      ((xs.map cost).sum:ℝ)=(xs.map (fun x => (cost x:ℝ))).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,NNReal.coe_add,ih]
  rw [sum_real]
  exact NativeMemoryCertificateGroups.budget out eps root t stored u keep

include stored inside in
theorem weighted (unit : ℝ) (positive : 0<unit)
    (lower : ∀e∈NativeAdjacentBoundaries.edges (subtree node) label,unit≤e.1) :
    ((NativeAdjacentBoundaries.edges (subtree node) label).map
      (fun e => (NativeMemoryCertificateGroups.query out eps e.2.1 e.2.2:ℝ)/e.1)).sum≤
        (2*(u.tree.links.map (fun e => (e.id:ℝ))).sum)/unit :=
  (NativeAdjacentBoundaries.uniform _ _ _ unit positive lower).trans
    (div_le_div_of_nonneg_right (budget out eps δ η ν np i packet root t stored u inside) positive.le)

end UndirectedSSSP.NativeMemoryPacketBills
