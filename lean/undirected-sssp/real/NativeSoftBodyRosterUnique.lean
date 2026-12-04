import NativeMemoryJobs

/-! Each registered memory copy occurs once. The certificate and radius
ordering preserves the complete real subsequence, also when virtual
tickets share their original host. -/
namespace UndirectedSSSP.NativeSoftBodyRosterUnique
open NativeCopiedRows (Copy)
open NativeRoles (Address available tickets Table)
open NativeMemoryTargets (oldCopies copies)
open NativeMarkedFiberJobs (Anchors)
open scoped NNReal

private theorem partition (xs : List A) (part : A→List B) (label : B→A)
    (distinct : xs.Nodup) (local_ : ∀ x,(part x).Nodup)
    (belongs : ∀x y,y∈part x→label y=x) : (xs.flatMap part).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => local_ x,distinct.imp ?_⟩
  intro x y ne z xz yz
  exact ne ((belongs x z xz).symm.trans (belongs y z yz))

theorem roles (data : Table n b) : (tickets data).Nodup := by
  apply partition _ _ Address.site (List.nodup_finRange _)
  · intro x
    have unique : (available (data.get x).hard).Nodup := by cases (data.get x).hard <;> decide
    exact unique.map (fun _ _ h => congrArg Address.role h)
  · intro x y hy;obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy;rfl

theorem old (data : Table n b) (num : Nat) (A : Anchors n trees) : (oldCopies data num A).Nodup := by
  apply partition _ _ Copy.role (roles data)
  · intro x
    apply (List.nodup_finRange _).map
    intro i j same
    exact Fin.ext (congrArg (fun c => c.slot.val) same)
  · intro x y hy;obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy;rfl

theorem lanes (mem : NativeBodyMemory.Table n ℝ) (xs : List (Copy n c)) (nd : xs.Nodup) :
    (copies mem xs).Nodup := by
  apply partition _ _ NativeMemoryCopies.drop nd
  · intro x
    apply List.Nodup.filter
    exact (List.nodup_finRange 2).map (fun i j eq => by
      have h := congrArg (fun (a : Copy n (2*c)) => NativeMemoryCopies.lane a.slot) eq
      simpa [NativeMemoryCopies.lift] using h)
  · intro x y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
    exact NativeMemoryCopies.drop_lift _ _

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m} {p : OriginalMarks.Prepared es s k}
    (g : HardeningPipeline.Geometry es p)

theorem real_stream (xs : List (Copy n c)) :
    (NativePassiveRoster.arrange g xs).filter (fun a => a.role.role.real)=xs.filter (fun a => a.role.role.real) := by
  let more := (List.finRange g.bodyCount).flatMap (NativePassiveRoster.batch g xs)
  have none_ : (more.filter (fun a => a.role.role.real))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a present
    obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp present
    simp [((NativePassiveRoster.in_batch g xs j a).mp hit).2.1]
  change ((xs.filter (NativePassiveRoster.fixed g)++more).filter _)=_
  rw [List.filter_append,none_,List.append_nil,List.filter_filter]
  apply List.filter_congr
  intro a _
  cases bit : a.role.role.real <;> simp [NativePassiveRoster.fixed,bit]

open NativeMemoryJobs (Forest)
open NativeGroupedSolve (Parameters)
open ExecutableFrontend (InputEdges SourceMask)
variable {es' : InputEdges n m ℝ≥0} {mask : SourceMask es' s}
variable (q : mask.Quotient) (p' : Parameters) (D : Forest q.addresses.size)

theorem roster : (NativeMemoryJobs.roster q p' D).Nodup := lanes _ _ (old _ _ _)

theorem reals : ((NativeMemoryJobs.orderedRoster q p' D).filter (fun a => a.role.role.real)).Nodup := by
  rw [NativeMemoryJobs.orderedRoster,real_stream]
  exact ((NativeMemoryJobs.physicalRoster_perm q p' D).nodup_iff.mpr (roster q p' D)).filter _

end UndirectedSSSP.NativeSoftBodyRosterUnique
