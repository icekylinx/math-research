import NativeMergeHierarchy
import Mathlib.Data.List.Nodup

/-! Exact total volume of a native named union forest and its threshold
subtrees. Every original integer name occurs once across the retained
roots, including isolated names and equal-height unions. -/
namespace UndirectedSSSP.NativeForestVolume

open NativeMergeHierarchy (State Valid Tree)
variable {n : Nat} {I W : Type*}

private def row (s : State n I W) (r : Fin n) := (s.trees.get r).elim [] Tree.leaves

private theorem owns_iff (s : State n I W) (r x : Fin n) :
    x∈row s r ↔ NativeMergeHierarchy.owns s r x := by
  unfold row NativeMergeHierarchy.owns
  cases read : s.trees.get r <;> simp

theorem all_names (s : State n I W) (good : Valid s) :
    ((NativeMergeHierarchy.forest s).flatMap Tree.leaves).Perm (List.finRange n) := by
  let xs := List.finRange n
  have expand (rs : List (Fin n)) :
      ((rs.filterMap s.trees.get).flatMap Tree.leaves)=rs.flatMap (row s) := by
    induction rs with
    | nil => rfl
    | cons r rest ih =>
      cases read : s.trees.get r <;> simp [row,read,ih]
  rw [NativeMergeHierarchy.forest,expand]
  have nd : (xs.flatMap (row s)).Nodup := by
    apply List.nodup_flatMap.2
    constructor
    · intro r _
      unfold row
      cases read : s.trees.get r with
      | none => exact .nil
      | some t => exact good.unique _ _ read
    · apply (List.nodup_finRange n).imp
      intro r j different
      apply List.disjoint_left.mpr
      intro x a b
      have aa := (good.cells r x).mp ((owns_iff s r x).mp a)
      have bb := (good.cells j x).mp ((owns_iff s j x).mp b)
      exact different (aa.symm.trans bb)
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).mpr
  intro x
  constructor
  · exact fun _ => List.mem_finRange x
  · intro _
    have found := (good.cells _ x).mpr rfl
    exact List.mem_flatMap.mpr ⟨_,List.mem_finRange _,(owns_iff s _ x).mpr found⟩

theorem cut_names (allow : W → Bool) (t : Tree n I W) :
    (t.cutSubtrees allow).flatMap Tree.leaves=t.leaves := by
  induction t with
  | leaf => simp [Tree.cutSubtrees]
  | join l e r il ir =>
    cases h : allow e.height <;> simp [Tree.cutSubtrees,h,il,ir,Tree.leaves]

theorem cut_volume (s : State n I W) (good : Valid s) (allow : W → Bool) :
    (((NativeMergeHierarchy.cutForest s allow).map (fun t => t.leaves.length)).sum) = n := by
  have eq := (all_names s good).length_eq
  rw [List.length_finRange] at eq
  have flatten : (NativeMergeHierarchy.cutForest s allow).flatMap Tree.leaves =
      (NativeMergeHierarchy.forest s).flatMap Tree.leaves := by
    simp [NativeMergeHierarchy.cutForest,List.flatMap_assoc,cut_names]
  rw [←List.length_flatMap,flatten,eq]

end UndirectedSSSP.NativeForestVolume
