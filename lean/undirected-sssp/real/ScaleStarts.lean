import NativeHardening
import SSSP.GroupingCosts

/-! The actual near-component counts and median purchases pay for the
independent scale starts. This records the shared charge for large
components and the distinct small candidates, before placing the roots. -/

namespace UndirectedSSSP.ScaleStarts

open scoped BigOperators NNReal

variable {n m : Nat}

def largeCount (labels : Vector (Fin n) n) (k : Nat) : Nat :=
  let sizes := NativeHardening.sizeTable labels
  ((List.finRange n).filter fun j => decide (k ≤ sizes.get j)).length

private theorem size_eq_card (labels : Vector (Fin n) n) (j : Fin n) :
    (NativeHardening.sizeTable labels).get j =
      (Finset.univ.filter fun v : Fin n => labels.get v = j).card := by
  rw [NativeHardening.sizeTable_get,List.count_eq_length_filter,List.filter_map,List.length_map]
  let xs := (List.finRange n).filter (fun v => labels.get v == j)
  have distinct := (List.nodup_finRange n).filter (fun v => labels.get v == j)
  have same : xs.toFinset = (Finset.univ.filter fun v : Fin n => labels.get v = j) := by
    ext v
    simp [xs]
  rw [← same,List.toFinset_card_of_nodup distinct]
  rfl

/-- Large component fibers and active small candidates are vertex-disjoint. -/
theorem disjoint_count {D : Type*} [LinearOrder D] (zero : D) (prices : Fin n → D)
    (labels : Vector (Fin n) n) (k : Nat) :
    (NativeHardening.live zero prices labels k).length + largeCount labels k*k ≤ n := by
  let sizes := NativeHardening.sizeTable labels
  let large := Finset.univ.filter (fun j : Fin n => k ≤ sizes.get j)
  let covered := Finset.univ.filter (fun x : Fin n => labels.get x ∈ large)
  let live := NativeHardening.live zero prices labels k
  have masks : Disjoint live.toFinset covered := by
    rw [Finset.disjoint_left]
    intro x hx hs
    have actual := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    change decide (zero < prices x ∧ sizes.get (labels.get x) < k) = true at actual
    have lower := (of_decide_eq_true actual).2
    have upper : k ≤ sizes.get (labels.get x) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).2
    omega
  have bigCount : large.card = largeCount labels k := by
    let xs := (List.finRange n).filter (fun j => decide (k ≤ sizes.get j))
    have equal : xs.toFinset = large := by ext j; simp [xs,large]
    rw [← equal,List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    rfl
  have fibers :
      (∑ j ∈ large, (NativeHardening.sizeTable labels).get j) = covered.card := by
    simp only [size_eq_card]
    exact Finset.sum_card_fiberwise_eq_card_filter Finset.univ large labels.get
  have size : large.card*k ≤ covered.card := by
    calc
      _ = ∑ _j ∈ large, k := by simp
      _ ≤ ∑ j ∈ large, (NativeHardening.sizeTable labels).get j :=
        Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
      _ = _ := fibers
  have liveND : live.Nodup := (List.nodup_finRange n).filter _
  have union := Finset.card_le_univ (live.toFinset ∪ covered)
  rw [Finset.card_union_of_disjoint masks,List.toFinset_card_of_nodup liveND,Fintype.card_fin] at union
  rw [bigCount] at size
  change live.length + _ ≤ _
  omega

noncomputable def nativeStarts (es : NativeHardening.Edges n m) (prices : Fin n → ℝ≥0)
    (d : Nat) (G A : ℝ≥0) : Nat :=
  let result := NativeHardening.prepareReal es prices (2*d) d G A
  1 + largeCount result.near (2*d) + result.answer.purchases.length

theorem native_starts_le (es : NativeHardening.Edges n m) (prices : Fin n → ℝ≥0)
    (d : Nat) (hd : 0 < d) (G A : ℝ≥0) (M H₀ : ℝ) :
    nativeStarts es prices d G A ≤ 1 + 2*(n/(2*d)) := by
  let k := 2*d
  let model := NativeGrouping.hardeningInput es prices k d hd G A M H₀
  let labels := NativeHardening.nearLabels es prices G A
  have live := congrArg List.length (NativeHardening.live_number es prices k d hd G A M H₀)
  simp only [List.length_map] at live
  have space := disjoint_count 0 prices labels k
  change (NativeHardening.live 0 prices labels k).length + largeCount labels k*k ≤ n at space
  rw [live] at space
  have bound := SSSP.OrderedGrouping.Costs.starts_from_disjoint model.cover hd
    (largeCount labels k) n space
  have chosen := congrArg List.length (NativeHardening.grouping_certificate es prices k d hd G A M H₀).1
  simp only [SSSP.OrderedGrouping.Comparison.Answer.rename,List.length_map] at chosen
  change 1 + largeCount labels k + (NativeHardening.grouping es prices k d G A).purchases.length ≤ _
  rw [chosen]
  exact bound

end UndirectedSSSP.ScaleStarts
