import NativeSoftBodyRosterUnique
import NativeSoftBodyPlacementIdentity

/-! Original root-local lane ranks are unique in the actual passive
placement roster, including the radius-ordered virtual rows. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyLocalCopies
open scoped NNReal
open NativeCopiedRows (Copy)
open NativePassiveRoster (batch bins fixed arrange)
open NativeBodyMemory (bodyOrder)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m} {p : OriginalMarks.Prepared es s k}
    (g : HardeningPipeline.Geometry es p)

private theorem batch_unique (xs : List (Copy n c)) (nd : xs.Nodup) (j : Fin g.bodyCount) : (batch g xs j).Nodup := by
  let sites := (bodyOrder g j).map Prod.fst
  have perm := (NativePassiveRoster.site_rows g j).map Prod.fst
  have unique : sites.Nodup := perm.nodup_iff.mpr (by simpa [Function.comp_def] using BodyAssembly.bodySites_nodup g.owner.get j)
  change ((bodyOrder g j).flatMap (fun e => (bins xs).get e.1)).Nodup
  rw [show (bodyOrder g j).flatMap (fun e => (bins xs).get e.1)=sites.flatMap (fun i => (bins xs).get i) by simp [sites,List.flatMap_map]]
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => ?_,unique.imp ?_⟩
  · rw [bins,BusinessIndex.bucketed_at];exact nd.filter _
  · intro a b ne z za zb
    exact ne (((NativePassiveRoster.in_bin xs a z).mp za).2.2.symm.trans ((NativePassiveRoster.in_bin xs b z).mp zb).2.2)

theorem arranged (xs : List (Copy n c)) (nd : xs.Nodup) : (arrange g xs).Nodup := by
  change (xs.filter (fixed g)++(List.finRange _).flatMap (batch g xs)).Nodup
  apply List.nodup_append.mpr
  refine ⟨nd.filter _,List.nodup_flatMap.mpr ⟨fun j _ => batch_unique g xs nd j,(List.nodup_finRange _).imp ?_⟩,?_⟩
  · intro a b ne z za zb
    exact ne (Option.some.inj (((NativePassiveRoster.in_batch g xs a z).mp za).2.2.symm.trans ((NativePassiveRoster.in_batch g xs b z).mp zb).2.2))
  · intro a ha b hb same
    subst b
    obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hb
    obtain ⟨_,hidden,owner⟩ := (NativePassiveRoster.in_batch g xs j a).mp hit
    have early := (List.mem_filter.mp ha).2
    simp [fixed,hidden,owner] at early

open NativeMemoryJobs (Forest Handle)
open NativeGroupedSolve (Parameters)
open ExecutableFrontend (InputEdges SourceMask)
open NativeLaneForest (Request localRows coordinate)
open NativeScopedPlacements (anchor)
variable {es' : InputEdges n m ℝ≥0} {mask : SourceMask es' s}
variable (q : mask.Quotient) (p' : Parameters) (D : Forest q.addresses.size) (δ ε ν : ℝ)
local notation "pool" => NativeMemoryJobs.requests q p' D δ ε ν
local notation "req" => NativeMemoryJobs.request q p' D δ ε ν
local notation "ordered" => NativeMemoryJobs.orderedRoster q p' D

theorem ordered_unique : (ordered).Nodup := arranged _ _
  ((NativeMemoryJobs.physicalRoster_perm q p' D).nodup_iff.mpr (NativeSoftBodyRosterUnique.roster q p' D))

theorem requests : (pool).Nodup := by
  unfold NativeMemoryJobs.requests
  apply List.pairwise_map.mpr
  apply (ordered_unique q p' D).imp_of_mem
  intro x y hx hy ne same
  exact ne (NativeSoftBodyPlacementIdentity.distinct q p' D δ ε ν x y hx hy (congrArg coordinate same))

theorem local_unique (i : Fin D.count) :
    ((localRows D.count (pool) i.val).map anchor).Nodup := by
  let xs := pool
  have nd : xs.Nodup := requests q p' D δ ε ν
  have bucket := nd.filter (fun q => decide (NativeLaneForest.rootKey D.count q.root=some i))
  unfold localRows
  rw [dite_eq_left i.isLt,NativeLaneForest.bins,BusinessIndex.bucketed_at]
  apply List.pairwise_map.mpr
  apply List.pairwise_filterMap.mpr
  apply bucket.imp_of_mem
  intro a b ha hb ne x hx y hy eq
  have fromA : a∈xs := (List.mem_filter.mp ha).1
  have fromB : b∈xs := (List.mem_filter.mp hb).1
  obtain ⟨j,za⟩ := a
  obtain ⟨k,zb⟩ := b
  dsimp only at hx hy
  split at hx
  · rename_i h
    subst j
    cases hx
    split at hy
    · rename_i h
      subst k
      cases hy
      exact ne (NativeSoftBodyPlacementIdentity.requests q p' D δ ε ν fromA fromB (Prod.ext rfl (congrArg OrderedCuts.rank eq)))
    · contradiction
  · contradiction

end UndirectedSSSP.NativeSoftBodyLocalCopies
