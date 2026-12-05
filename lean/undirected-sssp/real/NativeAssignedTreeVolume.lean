import NativeAssignedCalibratedJobs
import NativeMemoryTreeVolume

/-! Count every leaf of the two installed placement passes from their
own request buckets, including padding and all sixteen physical lanes. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeAssignedTreeVolume
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Forest capacity)
open NativeGraftInventory (range_indices)
open NativeMemoryTreeVolume (sum_two)
open OrderedCuts (rank)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
    (q : mask.Quotient) (p : NativeGroupedSolve.Parameters) (D : Forest q.addresses.size)
    (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (guard : 1≤p.guard)
    (η ν : ℝ) (np : 0<ν)
local notation "missing" => NativeFiberJobs.source q seed
local notation "G" => NativeGroupedSolve.geometry q p
local notation "first" => NativeAssignedRegularExecution.family q p D δ seed inside dp guard (fun _ => 0) (fun _ => 0)
local notation "before" => NativeAssignedRegularForest.frame D missing G δ p.guard inside dp guard
local notation "groups" => NativeAssignedRegularForest.buckets D missing
local notation "requests" => NativeAssignedPromotedJobs.requests q p D δ seed inside dp guard η ν
local notation "second" => NativeLaneForest.localRows D.count requests
local notation "Y" => NativeAssignedPromotedJobs.family q p D δ seed inside dp guard η ν np

theorem first_total : ((List.finRange D.count).map (fun i => rank.lpack ((first).trees i.val))).sum≤
    3*NativeMemoryCallbackVolume.population D+2*(8*q.addresses.size*capacity q D) := by
  have point (i : Fin D.count) : rank.lpack ((first).trees i.val)≤3*rank.lpack (D.trees i.val)+2*((groups).get i).length := by
    rw [NativeAssignedRegularExecution.installed]
    change rank.lpack ((before i.val).tree)≤_
    unfold NativeAssignedRegularForest.frame
    rw [dite_eq_left i.isLt]
    apply (Nat.le_add_right _ 2).trans
    apply (NativeScopedPlacements.population _ _).trans
    rw [List.length_map]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (List.length_filterMap_le ..)) _
  have total := sum_two (List.finRange D.count) (fun i => rank.lpack ((first).trees i.val))
    (fun i => rank.lpack (D.trees i.val)) (fun i => ((groups).get i).length) 3 2 (fun i _ => point i)
  have mass : ((List.finRange D.count).map (fun i => ((groups).get i).length)).sum≤
      (NativeAssignedRegularForest.roster D missing).length := NativeBucketVolume.bucket_mass _ _
  have size : (NativeAssignedRegularForest.roster D missing).length≤8*q.addresses.size*capacity q D := by
    rw [(NativeAssignedRegularIdentities.perm D missing).length_eq]
    simpa only [List.length_finRange] using List.length_filter_le (NativeAssignedRegularIdentities.canonical D missing) (List.finRange _)
  unfold NativeMemoryCallbackVolume.population
  rw [←range_indices]
  simp only [List.map_map,Function.comp_def]
  exact total.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (mass.trans size)) _)

theorem final : ((List.finRange D.count).map (fun i => rank.lpack ((Y).trees i.val))).sum≤
    64*(3*NativeMemoryCallbackVolume.population D+2*(8*q.addresses.size*capacity q D))+
      2*(NativeMemoryJobs.roster q p D).length := by
  have point (i : Fin D.count) : rank.lpack ((Y).trees i.val)≤64*rank.lpack ((first).trees i.val)+2*(second i.val).length := by
    have after := NativePassiveFrames.population ν (NativeLaneAnchors.tree ν ((first).trees i.val))
      (fun x => NativePassiveForest.virtual (rank x)) (second i.val)
    change rank.lpack ((Y).trees i.val)+3≤4*rank.lpack (NativeLaneAnchors.tree ν ((first).trees i.val))+2*(second i.val).length at after
    rw [NativeLaneAnchors.leaves] at after
    omega
  have grouped := sum_two (List.finRange D.count) (fun i => rank.lpack ((Y).trees i.val))
    (fun i => rank.lpack ((first).trees i.val)) (fun i => (second i.val).length) 64 2 (fun i _ => point i)
  have bucket := NativeMemoryTreeVolume.local_count D.count requests
  have count : (requests).length=(NativeMemoryJobs.roster q p D).length := by
    change ((NativePassiveRoster.arrange G (NativeMemoryJobs.physicalRoster q p D)).map _).length=_
    rw [List.length_map]
    exact (NativePassiveRosterVolume.perm _ _).length_eq.trans (NativeMemoryJobs.physicalRoster_perm q p D).length_eq
  rw [count] at bucket
  exact grouped.trans (Nat.add_le_add (Nat.mul_le_mul_left 64 (first_total q p D δ seed inside dp guard)) (Nat.mul_le_mul_left 2 bucket))

variable (limit : Nat) (ε : ℝ≥0) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "F" => NativeGraftedClocks.run q limit ε
local notation "out" => NativeMemoryGraft.compile F (NativeGraftedNames.build F) (NativeMemoryGraft.prices q ε)
local notation "old" => NativeMemoryGraft.run q limit ε eps
local notation "fresh" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np0" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "zero" => (0 : Fin (capacity q fresh))
variable (δ₀ : ℝ≥0)
local notation "family" => NativeAssignedPromotedJobs.family q P fresh δ₀ zero good δ₀.coe_nonneg large η micro np0

theorem actual : ((List.finRange (F).roots.size).map (fun i => rank.lpack ((family).trees i.val))).sum≤95872*q.addresses.size := by
  have physical := final q P fresh δ₀ zero good δ₀.coe_nonneg large η micro np0
  have eqPop : NativeMemoryCallbackVolume.population fresh=NativeMemoryCallbackVolume.population old := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    have h := congrArg List.length (NativeForestRetime.leaves_at (fit i))
    change rank.lpack (clocks i)=rank.lpack (((out).forest eps).trees i)
    simpa only [NativeMemoryTreeVolume.leaf_length,List.length_map] using h
  have cap := (NativePreplacementGraft.capacity_kept C cp out eps).le.trans (NativeMemoryCapacity.run_capacity q limit ε eps)
  have count := congrArg List.length (NativePreplacementRoster.copies q P old clocks fit (fresh).shapes (fresh).positive)
  simp only [List.length_map] at count
  have roster := (NativeMemoryJobs.physicalRoster_perm q P fresh).length_eq.symm.trans
    (count.trans (NativeMemoryJobs.physicalRoster_perm q P old).length_eq)
  rw [eqPop,roster] at physical
  have init := NativeMemoryCallbackVolume.actual q limit ε eps
  have last := NativeMemoryVolume.actual_roster q limit ε eps P
  change ((List.finRange (fresh).count).map (fun i => rank.lpack ((family).trees i.val))).sum≤_
  apply physical.trans
  have capCost := Nat.mul_le_mul_left (8*q.addresses.size) cap
  change 64*(3*NativeMemoryCallbackVolume.population old+2*(8*q.addresses.size*capacity q fresh))+
    2*(NativeMemoryJobs.roster q P old).length≤_
  omega

end UndirectedSSSP.NativeAssignedTreeVolume
