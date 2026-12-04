import NativeDiscoveryTravel
import NativeCertificateCachedBills

/-! The shared LCA distance is a pseudometric on physical leaves.
On a catalog subtree its diameter is at most its own fee sum. A sweep
from an arbitrary entry to its sorted outgoing tails and back uses
two such endpoint quotes and the cached adjacent-tail bill. -/
noncomputable section
namespace UndirectedSSSP.NativeDiscoveryMetric
open scoped NNReal
open NativeMergeHierarchy (Tree Link State Valid)
open NativeCertificateRestrictions (Node)
open NativePricedDiscovery (Arc)
variable {n d : Nat} {I W A : Type*}
variable (state : State n I W) (valid : Valid state) (fee : Link n I W→ℝ≥0)
local notation "dist" => NativeCertificateMetricCache.query state valid fee
local notation "root" => NativeCertificateMetricCache.rooted state valid fee
local notation "input" => NativeCertificateGraph.edges fee (NativeCertificateGraph.entries (NativeMergeHierarchy.forest state))

theorem correct (x y : Fin n) : dist x y=NativeTreeMetricIndex.distance input (root).tree x.castSucc y.castSucc := by
  exact NativeTreeMetricIndex.exact _ (root).valid _ _ ((root).allSites ▸ Finset.mem_univ _) ((root).allSites ▸ Finset.mem_univ _)

theorem triangle (x y z : Fin n) : dist x z≤dist x y+dist y z := by
  simp only [correct]
  exact NativeTreeMetricIndex.triangle .. 

theorem diameter (r : Fin n) (t : Tree n I W) (read : state.trees.get r=some t) (u : Node t)
    (x y : Fin n) (hx : x∈u.tree.leaves) (hy : y∈u.tree.leaves) :
    (dist x y:ℝ)≤(u.tree.links.map (fun e => (fee e:ℝ))).sum := by
  let cert := u.certificate (NativeCertificateNumerical.certificate state fee r t read)
  let joined := u.joined (valid.joined _ _ read)
  let path := cert.route joined x y hx hy
  have price := NativeTreeMetricRoutes.leg input (root).valid (NativeCertificateMetricCache.all_ids state valid fee)
    ((root).allSites ▸ Finset.mem_univ _) ((root).allSites ▸ Finset.mem_univ _) path
  change (dist x y:ℝ)≤path.cost at price
  exact price.trans ((cert.route_cost joined x y hx hy).trans_eq (NativeCertificateNumerical.subtree state fee r t read u))

def pathBill (metric : A→A→ℝ≥0) (xs : List A) := ((xs.zip xs.tail).map (fun p => metric p.1 p.2)).sum

theorem sweep (metric : A→A→ℝ≥0) (mass : ℝ≥0) (entry : A) (rows : List (Arc d A))
    (self : metric entry entry=0) (outbound : ∀a∈rows,metric entry a.tail≤mass)
    (inbound : ∀a∈rows,metric a.tail entry≤mass) :
    NativeDiscoveryTravel.travel metric entry entry rows≤mass+pathBill metric (rows.map Arc.tail)+mass := by
  have after (a : Arc d A) (rest : List (Arc d A)) (last : ∀q∈a::rest,metric q.tail entry≤mass) :
      NativeDiscoveryTravel.travel metric entry a.tail rest≤pathBill metric ((a::rest).map Arc.tail)+mass := by
    induction rest generalizing a with
    | nil => simpa [pathBill,NativeDiscoveryTravel.travel] using last a List.mem_cons_self
    | cons b bs ih =>
      have remaining := ih b (fun x m => last x (List.mem_cons_of_mem a m))
      change metric a.tail b.tail+_≤(metric a.tail b.tail+pathBill metric ((b::bs).map Arc.tail))+mass
      rw [add_assoc]
      exact add_le_add le_rfl remaining
  cases rows with
  | nil => simp [NativeDiscoveryTravel.travel,pathBill,self]
  | cons a rest =>
    exact (add_le_add (outbound a List.mem_cons_self) (after a rest inbound)).trans_eq (by ac_rfl)

theorem price (r : Fin n) (t : Tree n I W) (read : state.trees.get r=some t) (u : Node t)
    (origin : A→Fin n) (xs : List A) (keep : A→Bool) :
    (pathBill dist ((NativeCertificateCachedBills.selected state t origin xs keep u).map origin):ℝ)≤
      2*(u.tree.links.map (fun e => (fee e:ℝ))).sum := by
  have bills (rows : List A) : (pathBill dist (rows.map origin):ℝ)=NativeCertificateCachedBills.bill state valid fee origin rows := by
    induction rows with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b bs =>
        change ((dist (origin a) (origin b)+pathBill dist ((b::bs).map origin):ℝ≥0):ℝ)=
          (dist (origin a) (origin b):ℝ)+NativeCertificateCachedBills.bill state valid fee origin (b::bs)
        rw [NNReal.coe_add,ih]
  rw [bills]
  exact NativeCertificateCachedBills.local_budget state valid fee r t read origin xs keep u

end UndirectedSSSP.NativeDiscoveryMetric
