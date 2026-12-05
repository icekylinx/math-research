import NativeMountedRootVolume
import NativeMountedMemorySlotBounds
import NativeMemoryTreeVolume

/-! Linear population of the actual normalized mounted forest, including
padding below every old leaf and both final placement passes. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedCopyVolume
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Root Forest)
open NativeCappedForest (ClockTree graft)
open NativeOrdinaryGraftedService (mounted emit)
open NativeMemoryGraft (Fees)
open NativeOldFibers (leaves)
open OrderedCuts (rank)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 1200000

theorem graft_size (t : ClockTree) (inside : Site t→ClockTree) :
    rank.lpack (graft t inside)=((leaves t).map fun x => rank.lpack (inside x)).sum := by
  induction t with
  | vertex => simp [graft,leaves]
  | join l h r il ir => simp only [graft,rank.lpack,NativeClockVolume.cap_size,il,ir,leaves,List.map_append,
      List.sum_append,List.map_map,Function.comp_def]

private theorem indices (t : ClockTree) :
    (leaves t).map (fun x => (⟨rank x,OrderedCuts.rank_lt x⟩ : Fin (rank.lpack t)))=List.finRange _ := by
  apply List.map_injective_iff.mpr Fin.val_injective
  simp only [List.map_map,Function.comp_def,NativeGraftEnumeration.leaf_ranks,NativeGraftInventory.range_indices]

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (r : Root bank) (t : NativeOrdinaryGraftedMetric.Tape r)
local notation "leaf" => NativeMountedCopyFibers.cell fees t
local notation "old" => mounted r

theorem piece : rank.lpack (NativeMountedCopyFibers.tree fees t)≤2*(rank.lpack old+(emit r).length) := by
  let count := fun (i : Fin (rank.lpack old)) => (t.bins.get i).length
  let atLeaf := fun x : Site old => (⟨rank x,OrderedCuts.rank_lt x⟩ : Fin (rank.lpack old))
  let bits := fun x : Site old => NativeFiberRefinement.localTree (fun y => (leaf y).marks) (fun y => (leaf y).price) x
  have room (x : Site old) : rank.lpack (bits x)≤2*(1+count (atLeaf x)) := by
    change rank.lpack (NativeFiberRefinement.packet _ _ )≤_
    rw [NativeFiberRefinement.leaves]
    have eq : (leaf x).marks.length=count (atLeaf x) := by
      simp only [NativeMountedCopyFibers.read,List.length_map,count,atLeaf,NativeMountedCopyFibers.order]
      exact (NativeIntegerBuckets.perm _ _).length_eq
    rw [eq]
    exact (NativeFiberRefinement.depth_size _).2.trans (Nat.mul_le_mul_left 2 (by omega))
  have mass := NativeMemoryCallbackVolume.combine (leaves old) (fun x => rank.lpack (bits x)) (fun _ => 1)
    (fun x => count (atLeaf x)) (fun x _ => room x)
  have occupied : ((leaves old).map (fun x => count (atLeaf x))).sum=∑i,count i := by
    rw [←show (List.map atLeaf (leaves old)).map count=List.map (fun x => count (atLeaf x)) (leaves old) from List.map_map ..]
    rw [show (leaves old).map atLeaf=List.finRange _ from indices old,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  have single : ((leaves old).map (fun _ => 1:Site old→Nat)).sum=rank.lpack old := by simp [NativeMemoryTreeVolume.leaf_length]
  have bins (i : Fin (rank.lpack old)) :
      count i=((BusinessIndex.bucketed (NativeOrdinaryGraftedMetric.destination r) (emit r)).get i).length := by
    simp only [count,t.emitted,NativeOrdinaryGraftedMetric.table]
    rw [show ((BusinessIndex.bucketed _ _).map (List.map Prod.fst)).get i=_ from Vector.getElem_map _ i.isLt,List.length_map]
    rfl
  have counts : (∑i,count i)≤(emit r).length := by
    rw [Finset.sum_congr rfl (fun i _ => bins i)]
    exact NativeGroupedSlots.bucket_mass _ _
  change rank.lpack (graft old bits)≤_
  rw [graft_size]
  rw [occupied,single] at mass
  exact mass.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left counts _))

variable (f : Forest bank) (eps : 0<ε)
local notation "D" => NativeMountedCopyMemory.forest fees f eps

theorem forest : NativeMemoryCallbackVolume.population D≤1556*q.addresses.size := by
  let size := fun i : Fin f.roots.size => rank.lpack ((D).trees i.val)
  have each (i : Fin f.roots.size) : size i≤2*(rank.lpack (mounted f.roots[i])+(emit f.roots[i]).length) := by
    change rank.lpack (NativeMountedCopyMemory.atRoot (NativeMountedCopyMemory.pieces fees f eps) i.val).tree≤_
    rw [NativeMountedCopyMemory.root]
    change rank.lpack (NativeMountedCopyCalendar.tree fees f eps _ _)≤_
    rw [NativeRetimePayment.size (NativeMountedCopyCalendar.payment fees f eps _ _)]
    exact piece fees _ _
  have total := NativeMemoryCallbackVolume.combine (List.finRange f.roots.size) size
    (fun i => rank.lpack (mounted f.roots[i])) (fun i => (emit f.roots[i]).length) (fun i _ => each i)
  have supply := NativeMountedCopyUniqueness.volume f
  rw [←NativeGraftInventory.array_indices,List.flatMap_map,List.length_flatMap] at supply
  simp only [List.length_map] at supply
  have base := NativeMountedRootVolume.forest f
  unfold NativeMemoryCallbackVolume.population
  change ((List.range f.roots.size).map (fun i => rank.lpack ((D).trees i))).sum≤_
  rw [←NativeGraftInventory.range_indices,List.map_map]
  change ((List.finRange f.roots.size).map size).sum≤_
  omega

theorem roster (par : NativeGroupedSolve.Parameters) :
    (NativeMemoryJobs.roster q par D).length≤448*q.addresses.size := by
  let g := NativeGroupedSolve.geometry q par
  let tickets := NativeMemoryTargets.oldCopies (NativeRoles.table g) (D).count (D).names
  have granted := NativeMemoryTargets.copies_bound (NativeBodyMemory.fromGeometry g) tickets
  have count := NativeMemoryVolume.old_roster (NativeRoles.table g) (D).count (D).names
  have cap := NativeMountedMemorySlotBounds.capacity fees f eps
  calc
    _ ≤ 2*(7*q.addresses.size*NativeMemoryJobs.capacity q D) := granted.trans (Nat.mul_le_mul_left 2 count)
    _ ≤ 2*(7*q.addresses.size*32) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ cap)
    _ = _ := by ring

theorem final (par : NativeGroupedSolve.Parameters) (δ η ν : ℝ) :
    ((List.range (D).count).map (fun i => rank.lpack (NativeMemoryJobs.trees q par D δ η ν i))).sum≤498816*q.addresses.size := by
  have combined := NativeMemoryTreeVolume.final q par D δ η ν
  have roots := forest fees f eps
  have tickets := roster fees f eps par
  omega

end UndirectedSSSP.NativeMountedCopyVolume
