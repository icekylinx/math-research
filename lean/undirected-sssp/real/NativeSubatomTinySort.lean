import NativeSubatomTreeRows

/-! Sort the actual small MST-edge buckets without recomputing any
spanning forest or sorting all physical rows. Stable sorting keeps
their original integer handles. The sum of all comparison traces is
at most 4v (4 + 8 bits(bits(v+2))). -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomTinySort
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open Accounting (bits)
open NativeSubatomTreeRows (Ord lows)
open NativeSubatomTinyParts (graph Tiny)
open SSSP.OrderedGrouping.Costs (sort sort_correct sort_comparisons)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "G" => graph es conn s j
local notation "banks" => lows es conn s j
local notation "C" => Tiny es conn s j

def degree (n : Nat) := 4+8*bits (bits (n+2))

theorem power (n : Nat) : (4*NativeLocalPivots.limit n)^2≤2^degree n := by
  have bound : bits (n+2)≤2^bits (bits (n+2)) := Nat.lt_log2_self.le
  calc
    (4*NativeLocalPivots.limit n)^2 = 16*(bits (n+2))^8 := by unfold NativeLocalPivots.limit;ring
    _ ≤ 16*(2^bits (bits (n+2)))^8 := by gcongr
    _ = _ := by rw [degree,pow_add,←pow_mul];congr 2;omega

def compare (g : Edges t k) (a b : Fin k) := decide ((g.get a).weight≤(g.get b).weight)

def run :=
  let g := G
  (banks).map (sort (compare g))

theorem sorted (c : C) :
    let out := (run es conn s j).get c
    out.1.Perm ((banks).get c) ∧ out.1.Pairwise (fun a b => ((G).get a).weight≤((G).get b).weight) ∧
      out.2≤((banks).get c).length*degree n := by
  rw [show (run es conn s j).get c=_ from Vector.getElem_map _ c.isLt]
  let xs := (banks).get c
  have size := NativeSubatomTreeRows.size es conn s j c
  have small := NativeSubatomTinyParts.count es conn s j c
  have cap : xs.length≤2^degree n := size.trans ((Nat.pow_le_pow_left small.le 2).trans (power n))
  refine ⟨?_,?_,sort_comparisons _ _ _ cap⟩
  · rw [sort_correct];exact List.mergeSort_perm ..
  · rw [sort_correct]
    have tr (x y z : Ord es conn s j) (a : compare G x y=true) (b : compare G y z=true) :
        compare G x z=true := decide_eq_true ((of_decide_eq_true a).trans (of_decide_eq_true b))
    have tot (x y : Ord es conn s j) : (compare G x y || compare G y x)=true := by
      simpa only [compare,Bool.or_eq_true,decide_eq_true_eq] using le_total ((G).get x).weight ((G).get y).weight
    exact (List.pairwise_mergeSort tr tot _).imp of_decide_eq_true

theorem paid : (∑ c : C,((run es conn s j).get c).2)≤4*n*degree n := by
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => (sorted es conn s j c).2.2)
  have size : (∑ c : C,((banks).get c).length)≤(NativeSubatomInternalForest.selected es conn s j).length :=
    (NativeGroupedSlots.bucket_mass _ _).trans_eq List.length_finRange
  rw [←Finset.sum_mul] at all
  exact all.trans (Nat.mul_le_mul_right _ (size.trans (NativeSubatomInternalForest.count es conn s j)))

end UndirectedSSSP.NativeSubatomTinySort
