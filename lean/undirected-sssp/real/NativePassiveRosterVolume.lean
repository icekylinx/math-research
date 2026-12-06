import NativePassiveRoster

/-! Radius reordering visits each owned site exactly once, preserving the
multiplicity of every handle, including repeated copies of the same handle. -/
noncomputable section
namespace UndirectedSSSP.NativePassiveRosterVolume
open NativeBodyMemory (bodyOrder)
open NativeCopiedRows (Copy)
open NativePassiveRoster (arrange bins fixed)
variable {n m c k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} (g : HardeningPipeline.Geometry es p)

def localSites (j : Fin g.bodyCount) := (bodyOrder g j).map Prod.fst

theorem site_perm (j : Fin g.bodyCount) : (localSites g j).Perm ((BodyAssembly.bodySites g.owner.get).get j) := by
  simpa [localSites,List.map_map,Function.comp_def] using (NativePassiveRoster.site_rows g j).map Prod.fst

theorem local_mem (j : Fin g.bodyCount) (v : Fin n) : v∈localSites g j ↔ g.owner.get v=some j :=
  (site_perm g j).mem_iff.trans (BodyAssembly.bodySites_mem ..)

def visits := (List.finRange g.bodyCount).flatMap (localSites g)

theorem unique : (visits g).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun j _ => (site_perm g j).nodup_iff.mpr (BodyAssembly.bodySites_nodup _ j),?_⟩
  apply (List.nodup_finRange g.bodyCount).imp
  intro i j ne a ha hb
  exact ne (Option.some.inj (((local_mem g i a).mp ha).symm.trans ((local_mem g j a).mp hb)))

theorem visit_mem (v : Fin n) : v∈visits g ↔ ∃ j, g.owner.get v=some j := by simp [visits,local_mem]

private theorem filter_count {α : Type*} [DecidableEq α] (xs : List α) (f : α→Bool) (x : α) :
    (xs.filter f).count x=if f x then xs.count x else 0 := by
  cases h : f x
  · apply List.count_eq_zero.mpr
    simp [h]
  · exact List.count_filter h

private theorem bins_count (xs : List (Copy n c)) (a : Copy n c) (keys : List (Fin n)) (nd : keys.Nodup) :
    (keys.flatMap (bins xs).get).count a=if a.role.role.real=false ∧ a.site∈keys then xs.count a else 0 := by
  induction keys with
  | nil => simp
  | cons x xs' ih =>
    have ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.count_append,ih tail]
    simp only [bins,BusinessIndex.bucketed_at,filter_count]
    cases bit : a.role.role.real <;> by_cases eq : a.site=x <;> simp_all

theorem perm (xs : List (Copy n c)) : (arrange g xs).Perm xs := by
  apply List.perm_iff_count.mpr
  intro a
  have expansion : arrange g xs=xs.filter (fixed g) ++ (visits g).flatMap (bins xs).get := by
    simp [arrange,visits,localSites,List.flatMap_assoc,List.flatMap_map]
  rw [expansion,List.count_append,filter_count,bins_count xs a _ (unique g)]
  cases bit : a.role.role.real <;> cases own : g.owner.get a.site <;> simp [fixed,bit,own,visit_mem]

end UndirectedSSSP.NativePassiveRosterVolume
