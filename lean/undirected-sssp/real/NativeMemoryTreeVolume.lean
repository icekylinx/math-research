import NativeMemoryCallbackVolume
import NativeBucketVolume
import NativePassiveRosterVolume

/-! Physical forest population after both real placement passes. Every
request occurs in at most one root bucket. The bound includes lane leaves,
front and rear groups, unused placeholders, and balanced-packet padding. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeMemoryTreeVolume
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeCappedForest (ClockTree)
open NativeLaneForest (Request localRows bins)
open NativeOldFibers (leaves)
open OrderedCuts (rank)
variable {N n m : Nat} {trees : Nat→ClockTree}
  {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}

theorem leaf_length (t : ClockTree) : (leaves t).length=rank.lpack t := by
  have exact := congrArg List.length (NativeGraftEnumeration.leaf_ranks t)
  simpa only [List.length_map,List.length_range] using exact

theorem local_count (count : Nat) (xs : List (Request trees)) :
    ((List.finRange count).map (fun i => (localRows count xs i.val).length)).sum≤xs.length := by
  have each (i : Fin count) : (localRows count xs i.val).length≤((bins count xs).get i).length := by
    simp only [localRows,dite_eq_left i.isLt]
    exact List.length_filterMap_le ..
  have total (ks : List (Fin count)) :
      (ks.map (fun i => (localRows count xs i.val).length)).sum≤
        (ks.map (fun i => ((bins count xs).get i).length)).sum := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (each k) ih
  exact (total (List.finRange count)).trans (NativeBucketVolume.bucket_mass _ xs)

theorem sum_two {X : Type*} (xs : List X) (f g h : X→Nat) (c d : Nat)
    (each : ∀x∈xs,f x≤c*g x+d*h x) :
    (xs.map f).sum≤c*(xs.map g).sum+d*(xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have first := each a (by simp)
    have rest := ih (fun x hx => each x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

variable (q : mask.Quotient) (p : NativeGroupedSolve.Parameters) (D : NativeMemoryJobs.Forest q.addresses.size)

theorem first (δ : ℝ) (i : Nat) :
    rank.lpack (NativeMemoryJobs.oldTrees q p D δ i)≤5*rank.lpack (D.trees i) := by
  have bound := NativeExtremeGroups.physical_size (D.trees i)
    (NativeRegularFiberExecution.config (NativeRoles.table (NativeGroupedSolve.geometry q p)) δ D.names i)
    ((NativeMemoryFirstRoster.order D).rows i)
  rw [(NativeMemoryFirstRoster.order D).complete i |>.length_eq,leaf_length] at bound
  change rank.lpack (NativeMemoryJobs.oldTrees q p D δ i)+2≤_ at bound
  omega

theorem final (δ ε ν : ℝ) :
    ((List.range D.count).map (fun i => rank.lpack (NativeMemoryJobs.trees q p D δ ε ν i))).sum≤
      320*NativeMemoryCallbackVolume.population D+2*(NativeMemoryJobs.roster q p D).length := by
  let xs := NativeMemoryJobs.requests q p D δ ε ν
  have each (i : Fin D.count) :
      rank.lpack (NativeMemoryJobs.trees q p D δ ε ν i.val)≤320*rank.lpack (D.trees i.val)+
        2*(localRows D.count xs i.val).length := by
    have before := first q p D δ i.val
    have after := NativePassiveFrames.population ν
      (NativeLaneAnchors.tree ν (NativeMemoryJobs.oldTrees q p D δ i.val))
      (fun x => NativePassiveForest.virtual (rank x)) (localRows D.count xs i.val)
    change rank.lpack (NativeMemoryJobs.trees q p D δ ε ν i.val)+3≤
      4*rank.lpack (NativeLaneAnchors.tree ν (NativeMemoryJobs.oldTrees q p D δ i.val))+
      2*(localRows D.count xs i.val).length at after
    rw [NativeLaneAnchors.leaves] at after
    omega
  have combined := sum_two (List.finRange D.count)
    (fun i => rank.lpack (NativeMemoryJobs.trees q p D δ ε ν i.val))
    (fun i => rank.lpack (D.trees i.val)) (fun i => (localRows D.count xs i.val).length)
    320 2 (fun i _ => each i)
  have buckets := local_count D.count xs
  have total : xs.length=(NativeMemoryJobs.roster q p D).length := by
    change ((NativePassiveRoster.arrange (NativeGroupedSolve.geometry q p) (NativeMemoryJobs.physicalRoster q p D)).map _).length=_
    rw [List.length_map]
    exact (NativePassiveRosterVolume.perm _ _).length_eq.trans (NativeMemoryJobs.physicalRoster_perm q p D).length_eq
  rw [total] at buckets
  unfold NativeMemoryCallbackVolume.population
  rw [←NativeGraftInventory.range_indices]
  simp only [List.map_map,Function.comp_def]
  omega

theorem actual (limit : Nat) (η : ℝ≥0) (positive : 0<η) (δ ε ν : ℝ) :
    let D := NativeMemoryGraft.run q limit η positive
    ((List.range D.count).map (fun i => rank.lpack (NativeMemoryJobs.trees q p D δ ε ν i))).sum≤
      104576*q.addresses.size := by
  intro D
  have bound := final q p D δ ε ν
  have initial := NativeMemoryCallbackVolume.actual q limit η positive
  have roster := NativeMemoryVolume.actual_roster q limit η positive p
  change NativeMemoryCallbackVolume.population D≤_ at initial
  change (NativeMemoryJobs.roster q p D).length≤_ at roster
  omega

end UndirectedSSSP.NativeMemoryTreeVolume
