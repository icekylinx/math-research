import NativeForestLCA
import NativeMergeLCACuts

/-! Transport an actual forest LCA answer to cuts of the original merge
state. Disjoint roots never acquire an artificial finite common ancestor. -/
namespace UndirectedSSSP.NativeForestCuts
open NativeMergeHierarchy (State Tree Class Valid)
open NativeForestLCA (trees names)
open NativeMergeLCA (shape name key)
open MarkTree (Site)
variable {n : Nat} {I : Type*}

theorem listed (s : State n I Nat) (i : Fin (NativeMergeHierarchy.forest s).length) :
    (trees s).get i∈NativeMergeHierarchy.forest s := by
  exact List.getElem_mem i.isLt

theorem witness (s : State n I Nat) (t : Tree n I Nat) (present : t∈NativeMergeHierarchy.forest s) :
    ∃i,(trees s).get i=t := by
  obtain ⟨i,atI⟩ := List.mem_iff_get.mp present
  exact ⟨i,atI⟩

theorem local_cut (s : State n I Nat) (good : Valid s) (allow : Nat → Prop)
    (i : Fin (NativeMergeHierarchy.forest s).length) (x y : Site (shape ((trees s).get i))) :
    Class s allow (name _ x) (name _ y) ↔ ((trees s).get i).Cut allow (name _ x) (name _ y) := by
  have unique := (NativeForestLCA.partition s good).nodup_iff.mpr (List.nodup_finRange n)
  rw [NativeMergeHierarchy.class_in_forest]
  constructor
  · rintro ⟨t,found,inside⟩
    obtain ⟨j,atJ⟩ := witness s t found
    have left := (t.cut_inside allow inside).1
    rw [←atJ] at left
    have eq := NativeForestLCA.separate (trees s) unique (NativeMergePointers.name_mem _ x) left
    subst j
    simpa only [atJ] using inside
  · exact fun inside => ⟨_,listed s i,inside⟩

theorem different (s : State n I Nat) (good : Valid s) (allow : Nat → Prop)
    (i j : Fin (NativeMergeHierarchy.forest s).length) (apart : i≠j)
    (x : Site (shape ((trees s).get i))) (y : Site (shape ((trees s).get j))) :
    ¬Class s allow (name _ x) (name _ y) := by
  have unique := (NativeForestLCA.partition s good).nodup_iff.mpr (List.nodup_finRange n)
  rw [NativeMergeHierarchy.class_in_forest]
  rintro ⟨t,found,inside⟩
  obtain ⟨k,atK⟩ := witness s t found
  have both := t.cut_inside allow inside
  rw [←atK] at both
  have ik := NativeForestLCA.separate (trees s) unique (NativeMergePointers.name_mem _ x) both.1
  have jk := NativeForestLCA.separate (trees s) unique (NativeMergePointers.name_mem _ y) both.2
  exact apart (ik.trans jk.symm)

theorem cached (s : State n I Nat) (good : Valid s)
    (ordered : ∀t∈NativeMergeHierarchy.forest s,t.Ordered)
    (allow : Nat → Prop) (down : ∀{a b},a≤b → allow b → allow a)
    (x y : Fin n) (apart : x≠y) :
    Class s allow x y ↔ ∃h,NativeForestLCA.query (NativeForestLCA.prepare (trees s)) x y=some h ∧ allow h := by
  have partition := NativeForestLCA.partition s good
  have unique := partition.nodup_iff.mpr (List.nodup_finRange n)
  have cover (x : Fin n) : x∈names (trees s) := partition.mem_iff.mpr (List.mem_finRange x)
  obtain ⟨i,u,rfl⟩ := NativeForestLCA.covers (trees s) cover x
  obtain ⟨j,v,rfl⟩ := NativeForestLCA.covers (trees s) cover y
  by_cases eq : i=j
  · subst j
    rw [NativeForestLCA.same_root _ unique,local_cut s good]
    rw [NativeMergeLCACuts.exact _ (NativeForestLCA.local_unique _ unique i)
      (ordered _ (listed s i)) allow down u v apart]
    simp
  · rw [NativeForestLCA.different_roots _ unique i j eq]
    simp only [reduceCtorEq,false_and,exists_false,iff_false]
    exact different s good allow i j eq u v

end UndirectedSSSP.NativeForestCuts
