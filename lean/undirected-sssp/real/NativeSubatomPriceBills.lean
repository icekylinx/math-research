import NativeSubatomRoundedInner
import NativeSubatomOutsideBuckets

/-! Bound the actual binary-search receipts of all retained internal
edges and materialized donors. Indices in a component table span only
O(exponent) entries. Global names span O(exponent + bits v) entries.
Unregistered original edge positions incur no numerical work. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomPriceBills
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomBlockRadii (base owner)
open NativeSubatomBlockWindows (maxima)
open NativeSubatomTreeRows (Ord)
open NativeSubatomMeshCut (cuts locate)
open NativeSubatomBandGrid (height)
open NativeSubatomLocalGrid (span)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "g" => NativeSubatomBandGrid.grid es conn s j
local notation "priv" => NativeSubatomLocalGrid.grids es conn s j
local notation "G" => NativeSubatomTinyParts.graph es conn s j
local notation "tags" => NativeSubatomBlockWindows.modes es conn s j
local notation "run" => NativeSubatomRoundedInner.run es conn s j

def width := 2*(span es conn s j+height es conn s j)+1
def bill := Accounting.bits (width es conn s j)+4

theorem search {d : Nat} (bound : d≤width es conn s j) : DyadicTable.bits d≤Accounting.bits (width es conn s j) := by
  apply le_trans _ (LocalCosts.bits_mono bound)
  unfold DyadicTable.bits
  split <;> first | exact Nat.zero_le _ | rfl

theorem internal (k : Ord es conn s j) : ((run).get k).2≤bill es conn s j := by
  let e := (G).get k
  let w := e.weight
  let c := owner es conn s j e.left
  let z := (base es conn s j).get c
  let t := (cuts es conn s j).get c
  let H := (maxima es conn s j).get c
  have high : w≤H := NativeSubatomRoundedInner.bound es conn s j k
  have rd := NativeSubatomRoundedInner.read es conn s j k
  change (run).get k=NativeSubatomRoundedInner.encode g ((priv).get c) c ((tags).get c) t z w at rd
  rw [rd]
  by_cases cheap : w<t
  · simp only [NativeSubatomRoundedInner.encode,ite_eq_left cheap,bill];omega
  · simp only [NativeSubatomRoundedInner.encode,ite_eq_right cheap]
    cases tag : (tags).get c with
    | zero => change 1≤Accounting.bits (width es conn s j)+4;omega
    | isolated =>
      have same : t=z := NativeSubatomMeshCut.independent es conn s j c (.inr tag)
      have zw : z≤w := same ▸ le_of_not_gt cheap
      obtain ⟨band,r,_,found,_,_,d,cost⟩ := NativeSubatomLocalGrid.locate es conn s j c tag w zw (high.trans (le_max_right ..))
      simp only [found,Option.elim_some,bill]
      have bounded := search es conn s j (d.trans (show 2*span es conn s j+1≤width es conn s j from by unfold width;omega))
      omega
    | aligned i =>
      obtain ⟨band,r,_,found,_,_,d,cost⟩ := NativeSubatomBandGrid.locate es conn s j _ (NativeSubatomMeshCut.registered es conn s j c i tag)
        (max z w) (le_max_left ..) (max_le_max_left _ high)
      change locate g i (max z w)=some r at found
      simp only [found,Option.elim_some,bill]
      have bounded := search es conn s j (d.trans (show 2*height es conn s j+1≤width es conn s j from by unfold width;omega))
      omega

theorem paid : (∑ k : Ord es conn s j,((run).get k).2)≤4*n*bill es conn s j := by
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun k _ => internal es conn s j k)).trans
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
    Nat.mul_le_mul_right (bill es conn s j) (NativeSubatomInternalForest.count es conn s j)

theorem receipt {r : Option NativeSubatomDonorSlots.Bucket} {v : ℝ≥0}
    (full : NativeSubatomDonorSlots.Registered es conn s j r v) : (r.map (·.work)).getD 0≤bill es conn s j := by
  obtain ⟨a,rfl,_,d,cap,comparisons⟩ := full
  have fund := search es conn s j (cap.trans (show 2*height es conn s j+1≤width es conn s j from by unfold width;omega))
  change a.work≤Accounting.bits (width es conn s j)+4
  omega

end UndirectedSSSP.NativeSubatomPriceBills
