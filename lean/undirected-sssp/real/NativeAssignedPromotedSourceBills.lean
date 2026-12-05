import NativeAssignedPromotedRoster
import NativePreplacementRoster

/-! Install retained original-graph routes on the calibrated forest.
Every assigned/promoted packet's exact ordered stream is a restriction
of the original certificate. Its actual mixed purchases cost at most
one original certificate traversal divided by the installed host unit. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
namespace UndirectedSSSP.NativeAssignedPromotedSourceBills
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open NativeSoftBodyPacketSites (Packet tick)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeGraftInnerSources (Shape old)
open NativeCertificateRestrictions (Node)
open NativeReserveMetricBounds (span names)
open NativeGraftPacketHosts (host)
open NativePhysicalReserveTable (subtree embed)
open NativeSoftBodyPacketSites (container)
open OrderedCuts (rank)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0}
  {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)} {d : Directory _ f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "D" => out.forest eps
local notation "fresh" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "copy" => NativePreplacementRoster.copy q D clocks fit (fresh).shapes (fresh).positive
local notation "restore" => NativePreplacementRoster.castBack q D clocks fit (fresh).shapes (fresh).positive
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "base" => NativeMemoryPhysicalRoutes.quotes q P D
local notation "state" => NativeGraftCombinedRoster.state (NativeGraftPhysicalRouter.canonical q limit ε)

private def cached (a z : Handle q fresh) : NativeCertificateRouter.Quote G (NativeCappedMemory.anchors q P fresh) a z := by
  let cached := base (copy a) (copy z)
  refine ⟨cached.amount,?_⟩
  obtain ⟨l,h⟩ := cached.realized
  exact ⟨⟨l.horizontal,l.path,l.vertical,l.shift⟩,h⟩

local notation "pts" => NativeCappedMemory.anchors q P fresh

/-- Two separate callback IDs may occupy exactly the same graph vertex and
vertical offset. Their real path is a stationary original route. -/
def quote (a z : Handle q fresh) : NativeCertificateRouter.Quote G pts a z :=
  if same : (pts).site a=(pts).site z ∧ (pts).offset a=(pts).offset z then
    ⟨0, ⟨⟨0, by rw [same.1]; exact .point _, 0, by rw [same.2]; simp⟩, by simp [NativeClockGaps.Leg.cost]⟩⟩
  else cached out eps C cp a z

theorem quote_le (a z : Handle q fresh) :
    (quote out eps C cp a z).amount≤(base (copy a) (copy z)).amount := by
  unfold quote
  split
  · exact bot_le
  · exact le_rfl

theorem stationary (a z : Handle q fresh) (sameSite : (pts).site a=(pts).site z)
    (sameOffset : (pts).offset a=(pts).offset z) : (quote out eps C cp a z).amount=0 := by
  simp only [quote,dite_eq_left (And.intro sameSite sameOffset)]

variable (δ : ℝ) (seed : Fin (capacity q (NativePreplacementGraft.build C cp out eps))) (inside : (NativePreplacementGraft.build C cp out eps).fallback.tree<(NativePreplacementGraft.build C cp out eps).count) (dp : 0≤δ) (guard : 1≤(NativeRadialCompiler.parameters q.addresses.size).guard)
    (η ν : ℝ) (np : 0<ν)
local notation "first" => NativeAssignedRegularExecution.family q P fresh δ seed inside dp guard (fun _ => 0) (fun _ => 0)
local notation "frame" => NativeAssignedPromotedJobs.frames q P fresh δ seed inside dp guard η ν
local notation "Y" => NativeAssignedPromotedJobs.family q P fresh δ seed inside dp guard η ν np
local notation "tag" => NativeFiberJobs.handle Y T
local notation "keep" => NativeAssignedPromotedRoster.selected q P fresh δ seed inside dp guard η ν
local notation "real" => (NativeMemoryJobs.physicalRoster q P fresh).filter fun a => a.role.role.real
local notation "origin" => NativeMemoryCertificateOrigins.origin out eps
variable (offers : List (Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q (NativeRadialCompiler.parameters q.addresses.size) (NativePreplacementGraft.build C cp out eps))))
local notation "fare" => fun x y => (adjacent (quote out eps C cp) (buckets offers) x y).amount

def selected (i phase : Nat) : List (Handle q fresh) := (real).filter (keep i phase)

theorem component (i : Fin f.roots.size) (phase : Nat) :
    ∃r,∃t : Shape q,(state).trees.get r=some t ∧
      ∀a∈selected out eps C cp δ seed inside dp guard η ν i.val phase,old q (origin (copy a))∈t.leaves := by
  obtain ⟨r,t,stored,all⟩ := NativeRetimeComponentGeometry.component out eps i
  refine ⟨r,t,stored,?_⟩
  intro a member
  obtain ⟨realA,on⟩ := List.mem_filter.mp member
  have original := List.mem_map_of_mem (f:=copy) (List.mem_filter.mp realA).1
  have order : ((NativeMemoryJobs.physicalRoster q P fresh).map copy)=NativeMemoryJobs.physicalRoster q P D :=
    NativePreplacementRoster.copies q P D clocks fit (fresh).shapes (fresh).positive
  rw [order] at original
  have live := ((NativeMemoryJobs.roster_exact q P D _).mp ((NativeMemoryJobs.physicalRoster_perm q P D).mem_iff.mp original)).2
  apply all (copy a) live
  have home := (of_decide_eq_true on).1
  have step := NativeAssignedPromotedJobs.original_root q P fresh δ seed inside dp guard a
  have prior := NativePreplacementRoster.old_home q D clocks fit (fresh).shapes (fresh).positive a
  exact (step.trans prior).symm.trans home

theorem stream (i : Fin f.roots.size) (phase : Nat) (t : Shape q) (u : Node t)
    (covers : ∀a∈selected out eps C cp δ seed inside dp guard η ν i.val phase,old q (origin (copy a))∈u.tree.leaves) :
    (selected out eps C cp δ seed inside dp guard η ν i.val phase).map copy=
      NativeMemoryCertificateGroups.group out eps t u (fun a => keep i.val phase (restore a)) := by
  let kept := fun a : Handle q D => keep i.val phase (restore a)
  have order := NativePreplacementRoster.filtered q P D clocks fit (fresh).shapes (fresh).positive (keep i.val phase)
  change (selected out eps C cp δ seed inside dp guard η ν i.val phase).map copy=_ at order
  rw [order,NativeMemoryCertificateGroups.group,NativeSoftBodyRosterUnique.real_stream]
  conv_rhs => rw [List.filter_filter]
  apply List.filter_congr
  intro a listed
  change kept a=(kept a && decide (old q (origin a)∈u.tree.leaves))
  cases h : kept a with
  | false => rfl
  | true =>
    have present := order.symm ▸ List.mem_filter.mpr ⟨listed,h⟩
    obtain ⟨z,member,eq⟩ := List.mem_map.mp present
    have yes := eq ▸ covers z member
    simp [yes]

private theorem relabel {A B : Type} (convert : A→B) (cost : A→A→ℝ≥0) (tariff : B→B→ℝ) (xs : List A)
    (localCost : ∀a b,(cost a b:ℝ)≤tariff (convert a) (convert b)) :
    (span cost xs:ℝ)≤(((xs.map convert).zip (xs.map convert).tail).map (fun z => tariff z.1 z.2)).sum := by
  rw [NativeReserveMetricBounds.zipped,NNReal.coe_list_sum,←List.map_tail,List.zip_map]
  simp only [List.map_map,Function.comp_def]
  exact List.sum_le_sum fun z _ => localCost z.1 z.2

private theorem cheaper (xs : List (Handle q fresh)) : (span fare xs:ℝ)≤NativeMemoryInstalledRoutes.bill out eps (xs.map copy) := by
  apply relabel copy fare (fun a b => (NativeMemoryPhysicalRoutes.roads q P D a b).cost)
  intro a b
  rw [NativeMemoryPhysicalRoutes.priced]
  exact_mod_cast (NativeRetimeMixedService.cheaper (quote out eps C cp) (buckets offers) a b).trans (quote_le out eps C cp a b)

variable (i : Fin f.roots.size) (pkt : Packet (NativeLaneAnchors.tree ν ((NativeAssignedRegularExecution.family q (NativeRadialCompiler.parameters q.addresses.size) (NativePreplacementGraft.build C cp out eps) δ seed inside dp guard (fun _ => 0) (fun _ => 0)).trees i.val)))
local notation "node" => container (frame i.val) pkt
local notation "paid" => NativeMixedFrameBoundaries.packetCost fare (frame i.val) (tag i) pkt
local notation "rows" => selected out eps C cp δ seed inside dp guard η ν i.val (tick pkt)

def traversal := NativeMemoryInstalledRoutes.bill out eps ((rows).map copy)/(host pkt).height

theorem paid_traversal : paid≤traversal out eps C cp δ seed inside dp guard η ν i pkt := by
  apply (NativeAssignedPromotedPackets.exact_packet q P fresh δ seed inside dp guard η ν np fare i pkt).le.trans
  unfold NativeAssignedPromotedPackets.weighted traversal
  have positive := NativeMixedPacketCharges.host_pos pkt (NativeLaneAnchors.positive _ np ((first).widths i))
  apply div_le_div_of_nonneg_right _ positive.le
  have selectedRows : names (subtree node) (tag i ∘ embed node)=rows :=
    NativeAssignedPromotedRoster.names q P fresh δ seed inside dp guard η ν np i pkt
  exact (congrArg (fun xs => (span fare xs:ℝ)) selectedRows).le.trans (cheaper out eps C cp offers rows)

theorem bounded (r : Fin (NativeGraftCombinedNames.Count q)) (t : Shape q) (stored : (state).trees.get r=some t)
    (u : Node t) (covers : ∀a∈rows,old q (origin (copy a))∈u.tree.leaves) :
    paid≤(2*(u.tree.links.map (fun e => (e.id:ℝ))).sum)/(host pkt).height := by
  apply (paid_traversal out eps C cp δ seed inside dp guard η ν np offers i pkt).trans
  have positive := NativeMixedPacketCharges.host_pos pkt (NativeLaneAnchors.positive _ np ((first).widths i))
  apply div_le_div_of_nonneg_right _ positive.le
  rw [stream out eps C cp δ seed inside dp guard η ν i (tick pkt) t u covers]
  exact NativeMemoryInstalledRoutes.budget out eps r t stored u _

theorem actual : ∃r,∃t : Shape q,(state).trees.get r=some t ∧
    paid≤(2*(t.links.map (fun e => (e.id:ℝ))).sum)/(host pkt).height := by
  obtain ⟨r,t,stored,all⟩ := component out eps C cp δ seed inside dp guard η ν i (tick pkt)
  exact ⟨r,t,stored,bounded out eps C cp δ seed inside dp guard η ν np offers i pkt r t stored .root all⟩

end UndirectedSSSP.NativeAssignedPromotedSourceBills
