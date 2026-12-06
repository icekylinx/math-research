import NativeMountedMixedOffers
import NativeMountedExteriorBudget

/-! Bound the discovery quotes actually admitted to the final handle buckets.
Resident blocks generate one crossing per successive pair, and each original
child descriptor appears in a single parent roster. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedOfferVolume
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeMountedExteriorInstall (group pack residents)
open NativeClippedBoundaryTape (Row)
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (f : Forest bank) (eps : 0<ε)
local notation "rows" => NativeShadowMerge.records q limit
local notation "idx" => NativeRosterDirectory.build rows
local notation "B" => NativeMountedExteriorInstall.book f
local notation "blocks" => (NativeCatalogBoundaries.catalog rows).entries.attach

theorem group_size (a : NativeGroupKeys.Member rows) :
    (group B idx a).length≤NativeMountedExteriorBudget.degree a := by
  unfold group
  split
  · exact Nat.zero_le _
  · rename_i l e r fork
    split
    · exact Nat.zero_le _
    · let xs := residents B idx a l r e fork
      have k := NativeRosterFinish.size_positive rows idx a l r e fork
      have before : xs.length≤((idx).data.get (NativeGroupProjection.address rows a)).size :=
        (List.length_filterMap_le ..).trans (by rw [List.length_finRange];omega)
      apply le_trans _ before
      change (pack idx a l r e fork xs _).length≤xs.length
      have bound (ys : List (NativeMountedExteriorRows.Ends idx a l r e fork)) (sorted : ys.Pairwise (fun x y => x.index<y.index)) :
          (pack idx a l r e fork ys sorted).length≤ys.length := by cases ys <;> simp [pack,NativeMountedExteriorRows.issue]
      exact bound xs _

theorem exterior : (NativeMountedExteriorInstall.exterior f).length≤130*q.addresses.size := by
  have byGroup := NativeGraftTreeVolume.sum_bound blocks
    (fun a => (group B idx a).length) NativeMountedExteriorBudget.degree 1 (fun a _ => by simpa only [one_mul] using group_size f a)
  have catalogue := NativeMountedExteriorBudget.degree_bound (q:=q) (limit:=limit)
  have cast (xs : List (NativeGroupKeys.Member rows)) :
      (xs.map (fun a => (NativeMountedExteriorBudget.degree a:ℝ))).sum=((xs.map NativeMountedExteriorBudget.degree).sum:ℝ) := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
  rw [cast] at catalogue
  have numbers : ((blocks).map NativeMountedExteriorBudget.degree).sum≤2*NativeMemoryGraft.sourceCount q := by exact_mod_cast catalogue
  have ref := (NativeRadialCompiler.referenceGraph q).reference.index.size_le
  change ((blocks).flatMap (group B idx)).length≤_
  rw [List.length_flatMap]
  simp only [one_mul] at byGroup
  refine byGroup.trans (numbers.trans ?_)
  unfold NativeMemoryGraft.sourceCount
  omega

theorem choices : (NativeMountedExteriorInstall.choices f eps).length≤780*q.addresses.size := by
  have below := NativeGraftTreeVolume.sum_bound f.roots.toList (fun r => (NativeMountedInteriorSweep.inventory eps r).length)
    (fun r => OrderedCuts.rank.lpack (NativeOrdinaryGraftedService.mounted r)) 1
    (fun r _ => by simpa only [one_mul] using NativeMountedInteriorSweep.count eps r)
  have size := NativeMountedRootVolume.forest f
  rw [←NativeGraftInventory.array_indices,List.map_map] at below
  have outer := exterior f
  rw [NativeMountedExteriorInstall.choices,List.length_append,List.length_flatMap,←NativeGraftInventory.array_indices,List.map_map]
  simp only [List.map_map,Function.comp_def,one_mul] at below ⊢
  omega

theorem handles (fees : Fees q ε) : (NativeMountedMixedOffers.inventory fees f eps).length≤3194880*q.addresses.size :=
  (NativeMountedMixedOffers.volume fees f eps).trans ((Nat.mul_le_mul_left 4096 (choices f eps)).trans_eq (by omega))

end UndirectedSSSP.NativeMountedOfferVolume
