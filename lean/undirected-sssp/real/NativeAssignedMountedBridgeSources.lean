import NativeAssignedMountedPacketRates
import NativeCertificateMetricLaws

/-! Both ends of every expanded seam, including front/rear bridges, have a
checked source in their own physical buffered component. Equal source keys
therefore pay zero even when the two actual callback IDs differ. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeAssignedMountedBridgeSources
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryGraft (Fees)
open NativeGraftedClocks (Forest)
open NativeGraftInnerSources (Shape old)
open NativeCertificateRestrictions (Node)
open NativeSoftBodyPacketSites (Packet container tick)
open NativeGraftPacketHosts (host)
open NativePhysicalReserveTable (subtree embed)
open NativeReserveMetricBounds (names span)
open NativeRetimeMixedService (adjacent buckets)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0}
variable (fees : Fees q ε) (f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)) (eps : 0<ε) (η : ℝ)
local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "state" => NativeGraftCombinedRoster.state bank
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "H" => NativeMemoryJobs.Handle q D
local notation "good" => NativeAssignedMountedRows.mounted_root fees f eps
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok N
local notation "micro" => NativeMemoryRegistration.micro q
local notation "mp" => NativeMemoryRegistration.micro_positive q
local notation "first" => NativeAssignedRegularExecution.family q P D ε 0 good ε.coe_nonneg guard (fun _ => 0) (fun _ => 0)
local notation "frames" => NativeAssignedPromotedJobs.frames q P D ε 0 good ε.coe_nonneg guard η micro
local notation "Y" => (NativeAssignedMountedService.configuration fees f eps η).family
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "page" => NativeAssignedInertAnchors.expanded q P D ε 0 good ε.coe_nonneg guard η micro mp
local notation "key" => fun a : H => old q (NativeAssignedMountedOrigins.origin fees f eps a)
local notation "initial" => (NativeMemoryJobs.roster q P D).filter (fun a => a.role.role.real)
local notation "actual" => (NativeMemoryJobs.physicalRoster q P D).filter (fun a => a.role.role.real)
local notation "select_" => NativeAssignedPromotedRoster.selected q P D ε 0 good ε.coe_nonneg guard η micro
local notation "base" => NativePreparedSiteRoutes.base q P D
local notation "stock" => NativeMountedMixedOffers.inventory fees f eps
local notation "price" => fun a b : H => (adjacent (base) (buckets (stock)) a b).amount
local notation "metric" => NativeGraftCombinedMetric.query bank eps
local notation "lanes" => fun i : Fin f.roots.size => NativeLaneAnchors.tree micro ((first).trees i.val)

local notation "start" => NativeAssignedPromotedJobs.start q P D ε 0 good ε.coe_nonneg guard
local notation "atOld" => NativeAssignedMountedOrigins.location fees f eps
local notation "moved" => NativeAssignedPromotedJobs.clock q P D ε 0 good ε.coe_nonneg guard η micro
local notation "mid" => NativeAssignedInertAnchors.prior q P D ε 0 good ε.coe_nonneg guard η micro
local notation "native" => NativeAssignedFirstFixedRoots.native q P D ε 0 good ε.coe_nonneg guard η micro

theorem home (i : Fin f.roots.size) (x : MarkTree.Site ((Y).trees i.val)) (a : H) (named : page i x=some a) :
    NativeMemoryJobs.enabled q P D a=true ∧ (atOld a).tree=i.val := by
  have live_ := NativeAssignedInertAnchors.emitted q P D ε 0 good ε.coe_nonneg guard η micro mp i x a named
  have before : (start a).tree=(atOld a).tree := NativeAssignedPromotedJobs.original_root q P D ε 0 good ε.coe_nonneg guard a
  refine ⟨((NativeMemoryJobs.roster_exact q P D a).mp (List.mem_filter.mp live_).1).2,?_⟩
  rcases NativeAssignedInertAnchors.positions q P D ε 0 good ε.coe_nonneg guard η micro mp i x a named with found|found|found
  · exact before.symm.trans (show (start a).tree=i.val from congrArg Prod.fst found)
  · exact before.symm.trans (show (start a).tree=i.val from congrArg Prod.fst found)
  · have equal : (native a).tree=(atOld a).tree := congrArg Prod.fst (NativeAssignedFirstFixedRoots.cast_key
      (NativeAssignedFirstFixedRoots.physical_eq q P D ε 0 good ε.coe_nonneg guard).symm
      (NativeAssignedAnchorCoordinates.embed (NativeAssignedRegularForest.frame D (NativeFiberJobs.source q 0)
        (NativeGroupedSolve.geometry q P) ε P.guard good ε.coe_nonneg guard) (atOld a)))
    exact equal.symm.trans (congrArg Prod.fst found)

local notation "edges" => NativeAdjacentBoundaries.edges
local notation "metric_" => fun a b : H => (metric) (key a) (key b)

theorem component (i : Fin f.roots.size) :
    ∃r,∃t : Shape q,(state).trees.get r=some t ∧ ∃u : Node t,
      (∀x,x∈f.roots[i].raw.leaves ↔ old q x∈u.tree.leaves) ∧
      ∀e∈edges ((Y).trees i.val) (page i),key e.2.1∈u.tree.leaves ∧ key e.2.2∈u.tree.leaves ∧
        price e.2.1 e.2.2≤metric_ e.2.1 e.2.2 := by
  obtain ⟨r,t,saved,u,law,all⟩ := NativeAssignedMountedOrigins.component fees f eps i
  refine ⟨r,t,saved,u,law,?_⟩
  intro e present
  obtain ⟨x,y,left,right,_⟩ := NativeAssignedAnchorShortcuts.edge_sites _ _ e present
  obtain ⟨onA,rootA⟩ := home fees f eps η i x _ left
  obtain ⟨onB,rootB⟩ := home fees f eps η i y _ right
  have a := all _ onA rootA
  have b := all _ onB rootB
  exact ⟨a,b,NativeAssignedMountedPacketRates.price_le fees f eps saved _ _ onA onB (u.subset a) (u.subset b)⟩

theorem stationary (i : Fin f.roots.size) (e) (listed : e∈edges ((Y).trees i.val) (page i))
    (same : key e.2.1=key e.2.2) : price e.2.1 e.2.2=0 := by
  obtain ⟨_,_,_,_,_,paid⟩ := component fees f eps η i
  have le := (paid e listed).2.2
  change price e.2.1 e.2.2≤(metric) (key e.2.1) (key e.2.2) at le
  rw [same] at le
  exact le_antisymm (le.trans_eq (NativeCertificateMetricLaws.self _ _ _ _)) bot_le

private def owes (a b : H) := key a≠key b ∧
  ((NativeCappedMemory.anchors q P D).site a≠(NativeCappedMemory.anchors q P D).site b ∨
   (NativeCappedMemory.anchors q P D).offset a≠(NativeCappedMemory.anchors q P D).offset b)

private theorem free (i : Fin f.roots.size) (e) (listed : e∈edges ((Y).trees i.val) (page i))
    (off : ¬owes fees f eps e.2.1 e.2.2) : price e.2.1 e.2.2=0 := by
  classical
  by_cases key_ : key e.2.1=key e.2.2
  · exact stationary fees f eps η i e listed key_
  · have none := not_or.mp (fun h => off ⟨key_,h⟩)
    have at_ := NativeAssignedMountedAnchorOffers.at_site fees f eps e.2.1 e.2.2 (not_not.mp none.1)
    apply NNReal.coe_injective
    simpa only [not_not.mp none.2,sub_self,abs_zero,NNReal.coe_zero] using at_

def allowance (a b : H) : ℝ≥0 :=
  let points := NativeCappedMemory.anchors q P D
  if points.site a=points.site b then ⟨|points.offset b-points.offset a|,abs_nonneg _⟩ else (metric) (key a) (key b)

theorem enough (i : Fin f.roots.size) (e) (listed : e∈edges ((Y).trees i.val) (page i)) :
    price e.2.1 e.2.2≤allowance fees f eps e.2.1 e.2.2 := by
  let points := NativeCappedMemory.anchors q P D
  by_cases same : points.site e.2.1=points.site e.2.2
  · unfold allowance
    rw [if_pos same]
    exact NNReal.coe_le_coe.mp (NativeAssignedMountedAnchorOffers.at_site fees f eps e.2.1 e.2.2 same).le
  · unfold allowance
    rw [if_neg same]
    obtain ⟨_,_,_,_,_,paid⟩ := component fees f eps η i
    exact (paid e listed).2.2

def crossing (i : Fin f.roots.size) := by
  classical
  exact (edges ((Y).trees i.val) (page i)).filter
    (fun e => decide (owes fees f eps e.2.1 e.2.2))

theorem waived (i : Fin f.roots.size) (e) (seen : e∈edges ((Y).trees i.val) (page i))
    (excluded : e∉crossing fees f eps η i) : price e.2.1 e.2.2=0 := by
  classical
  apply free fees f eps η i e seen
  intro due
  exact excluded (List.mem_filter.mpr ⟨seen,decide_eq_true due⟩)

theorem outlay (i : Fin f.roots.size) :
    NativeAssignedAnchorShortcuts.cost price ((Y).trees i.val) (page i)≤
      ((crossing fees f eps η i).map (fun e => (allowance fees f eps e.2.1 e.2.2)/e.1.toNNReal)).sum := by
  classical
  let xs := edges ((Y).trees i.val) (page i)
  let actual := fun e : ℝ×H×H => price e.2.1 e.2.2/e.1.toNNReal
  let quoted := fun e : ℝ×H×H => allowance fees f eps e.2.1 e.2.2/e.1.toNNReal
  let differs := fun e : ℝ×H×H => decide (owes fees f eps e.2.1 e.2.2)
  have bound (ys : List (ℝ×H×H)) (sub : ys⊆xs) : (ys.map actual).sum≤((ys.filter differs).map quoted).sum := by
    induction ys with
    | nil => simp
    | cons e rest ih =>
      have tail := ih (fun a h => sub (List.mem_cons_of_mem _ h))
      have head := sub List.mem_cons_self
      by_cases off : ¬owes fees f eps e.2.1 e.2.2
      · have no : differs e=false := decide_eq_false off
        simp only [List.filter_cons,no,Bool.false_eq_true,if_false,List.map_cons,List.sum_cons]
        rwa [show actual e=0 from by simp [actual,free fees f eps η i e head off],zero_add]
      · have yes : differs e=true := decide_eq_true (not_not.mp off)
        simp only [List.filter_cons,yes,if_true,List.map_cons,List.sum_cons]
        exact add_le_add (div_le_div_of_nonneg_right (enough fees f eps η i e head) bot_le) tail
  exact bound xs (fun _ h => h)

end UndirectedSSSP.NativeAssignedMountedBridgeSources
