import NativeAssignedMountedOrigins
import NativeAssignedMountedAnchorWork
import NativeAssignedExpandedPackets
import NativeAssignedPromotedRoster
import NativeGraftCombinedBills

/-! Price the actual mounted packet occupants using the installed certificate
cache. The repeated copy occurrences are in compiled preorder. Each packet's
unnormalized bill fits twice the link mass of its own buffered component,
or of any smaller covering source subtree. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeAssignedMountedPacketRates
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

def residents (i : Fin f.roots.size) (k : Packet (lanes i)) := (actual).filter (select_ i.val (tick k))
def cost (i : Fin f.roots.size) (k : Packet (lanes i)) := NativeMixedFrameBoundaries.packetCost price (frames i.val) (page i) k

variable (i : Fin f.roots.size) (k : NativeSoftBodyPacketSites.Packet (NativeLaneAnchors.tree (NativeMemoryRegistration.micro q)
  ((NativeAssignedRegularExecution.family q (NativeRadialCompiler.parameters q.addresses.size) (NativeMountedCopyMemory.forest fees f eps)
    ε 0 (NativeAssignedMountedRows.mounted_root fees f eps) ε.coe_nonneg (NativeAssignedCalibratedJobs.guard_ok q.addresses.size) (fun _ => 0) (fun _ => 0)).trees i.val)))
local notation "visits" => residents fees f eps η i k

theorem belongs (a : H) (member : a∈visits) :
    NativeMemoryJobs.enabled q P D a=true ∧ (NativeAssignedMountedOrigins.location fees f eps a).tree=i.val := by
  obtain ⟨present,on⟩ := List.mem_filter.mp member
  have inRoster := (NativeMemoryJobs.physicalRoster_perm q P D).mem_iff.mp (List.mem_filter.mp present).1
  have root := NativeAssignedPromotedJobs.original_root q P D ε 0 good ε.coe_nonneg guard a
  exact ⟨((NativeMemoryJobs.roster_exact q P D a).mp inRoster).2,root.symm.trans (of_decide_eq_true on).1⟩

theorem stream (t : Shape q) (u : Node t) (covers : ∀a∈visits,key a∈u.tree.leaves) :
    visits=NativeCertificateCachedBills.selected (state) t (key) (initial) (select_ i.val (tick k)) u := by
  unfold residents NativeCertificateCachedBills.selected
  rw [←NativeAssignedMountedOrigins.ordered fees f eps]
  conv_rhs => rw [List.filter_filter]
  apply List.filter_congr
  intro a atA
  let keep := select_ i.val (tick k)
  change keep a=(keep a && decide (key a∈u.tree.leaves))
  cases found : keep a with
  | false => rfl
  | true => simp [covers a (List.mem_filter.mpr ⟨atA,found⟩)]

theorem price_le {r} {t : Shape q} (saved : (state).trees.get r=some t) (a b : H)
    (onA : NativeMemoryJobs.enabled q P D a=true) (onB : NativeMemoryJobs.enabled q P D b=true)
    (inA : key a∈t.leaves) (inB : key b∈t.leaves) : price a b≤(metric) (key a) (key b) := by
  apply ((NativeRetimeMixedService.cheaper (base) (buckets (stock)) a b).trans
    (NativePreparedSiteRoutes.cheaper q P D a b)).trans_eq
  change (NativeGraftPhysicalRouter.run q P D (NativeMemoryPhysicalRoutes.fallback q P D) limit ε a b).amount=_
  rw [NativeGraftPhysicalRouter.installed _ _ _ _ limit ε eps]
  exact NativeGraftPhysicalRouter.select q P D bank eps _ a b
    (NativeAssignedMountedOrigins.decoded fees f eps a onA) (NativeAssignedMountedOrigins.decoded fees f eps b onB)
    (NativeAssignedMountedOrigins.fits fees f eps a onA) (NativeAssignedMountedOrigins.fits fees f eps b onB)
    saved inA inB

theorem bounded {r} {t : Shape q} (saved : (state).trees.get r=some t) (u : Node t)
    (covers : ∀a∈visits,key a∈u.tree.leaves) :
    cost fees f eps η i k≤(2*(u.tree.links.map (fun e => (e.id:ℝ))).sum)/(host k).height := by
  have h := NativeMixedPacketCharges.host_pos k (NativeLaneAnchors.positive _ mp ((first).widths i))
  change NativeMixedFrameBoundaries.packetCost price (frames i.val) (page i) k≤_
  rw [NativeAssignedExpandedPackets.price]
  unfold NativeAssignedPromotedPackets.weighted
  rw [NativeAssignedPromotedRoster.names]
  apply div_le_div_of_nonneg_right _ h.le
  change (span price visits:ℝ)≤_
  let debit := fun xs : List H => ((xs.zip xs.tail).map (fun z => ((metric) (key z.1) (key z.2):ℝ))).sum
  calc
    _≤debit visits := by
      rw [NativeReserveMetricBounds.zipped,NNReal.coe_list_sum]
      simp only [List.map_map,Function.comp_def,debit]
      apply List.sum_le_sum
      intro z mem
      obtain ⟨left,right⟩ := List.of_mem_zip mem
      have last := List.mem_of_mem_tail right
      exact NNReal.coe_le_coe.mpr (price_le fees f eps saved z.1 z.2
        (belongs fees f eps η i k _ left).1 (belongs fees f eps η i k _ last).1 (u.subset (covers _ left)) (u.subset (covers _ last)))
    _≤_ := by
      rw [stream fees f eps η i k t u covers]
      exact NativeCertificateCachedBills.local_budget (state) (NativeGraftCombinedRoster.valid bank eps) (fun e => e.id)
        r t saved (key) (initial) (select_ i.val (tick k)) u

theorem actual :
    ∃r,∃t : Shape q,(state).trees.get r=some t ∧ ∃u : Node t,
      (∀x,x∈f.roots[i].raw.leaves ↔ old q x∈u.tree.leaves) ∧
      cost fees f eps η i k≤(2*(u.tree.links.map (fun e => (e.id:ℝ))).sum)/(host k).height := by
  obtain ⟨r,t,saved,u,law,all⟩ := NativeAssignedMountedOrigins.component fees f eps i
  refine ⟨r,t,saved,u,law,bounded fees f eps η i k saved u ?_⟩
  intro a here
  obtain ⟨on,home⟩ := belongs fees f eps η i k a here
  exact all a on home

end UndirectedSSSP.NativeAssignedMountedPacketRates
