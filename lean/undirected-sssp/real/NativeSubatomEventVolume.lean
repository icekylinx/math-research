import NativeSubatomEventOrder
import NativeMergeCost

/-! The exact, private and shared stages together contain O(v)
physical rows. The direct-address tables are traversed by component,
and neither the number of parallel physical input rows nor an
unrelated component multiplies the sorted-stage volume. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomEventVolume
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomTreeRows (Ord lows)
open NativeSubatomBlockRadii (Block)
open NativeSubatomTinyParts (Tiny)
open NativeSubatomEventOrder (Record schedule internal owners insider outsider tiny middle global)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "T" => Ord es conn s j
local notation "B" => Block es conn s j
local notation "C" => Tiny es conn s j
local notation "K" => (NativeSubatomInternalForest.selected es conn s j).length
local notation "cls" => NativeSubatomRoundedInner.run es conn s j
local notation "priv" => NativeSubatomLocalGrid.grids es conn s j
local notation "g" => NativeSubatomBandGrid.grid es conn s j

theorem tinySize : (tiny es conn s j).length≤K := by
  simp only [tiny,List.length_map,List.length_flatMap]
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  have same (c : C) := (NativeSubatomTinySort.sorted es conn s j c).1.length_eq
  simp only [same]
  exact (NativeGroupedSlots.bucket_mass _ _).trans_eq List.length_finRange

theorem middleSize : (middle es conn s j).length≤K := by
  simp only [middle,List.length_flatMap,List.length_map]
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun c _ => NativeSubatomEventOrder.volume _ _ ((owners es conn s j).get c))).trans
  exact (NativeGroupedSlots.bucket_mass _ _).trans_eq List.length_finRange

theorem globalSize : (global es conn s j).length≤K+5*n+1+2*(n/NativeLocalPivots.limit n) := by
  unfold global
  rw [List.length_map]
  apply (NativeSubatomEventOrder.volume ..).trans
  rw [List.length_append,outsider,List.length_map]
  have raw : (insider es conn s j).length≤K := (List.length_filterMap_le ..).trans_eq List.length_finRange
  have ext := NativeSubatomOutsideBuckets.count es conn s j
  omega

theorem measured : (schedule es conn s j).length≤17*n+1+2*(n/NativeLocalPivots.limit n) := by
  rw [schedule,List.length_append,List.length_append]
  have t := tinySize es conn s j
  have v := middleSize es conn s j
  have h := globalSize es conn s j
  have k := NativeSubatomInternalForest.count es conn s j
  omega

end UndirectedSSSP.NativeSubatomEventVolume
