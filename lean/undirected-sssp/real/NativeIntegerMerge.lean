import NativeMergeIndex

/-! Stable integer-bucket assembly with arbitrary retained physical IDs.
The merge stream performs no real sorting and emits each input once. -/
noncomputable section
namespace UndirectedSSSP.NativeIntegerMerge
open scoped BigOperators
open NativeMergeHierarchy (Link State Class Arc)
open Bottleneck (Path)
variable {n b : Nat} {I W : Type*}

def inflate (heights : Vector W b) (e : Link n I (Fin b)) : Link n I W :=
  ⟨e.tail,e.head,e.id,heights.get e.height⟩

def ordered (heights : Vector W b) (rows : List (Link n I (Fin b))) : List (Link n I W) :=
  let buckets := BusinessIndex.bucketed (fun e => some e.height) rows
  (List.finRange b).flatMap (fun i => (buckets.get i).map (inflate heights))

theorem ordered_mem (heights : Vector W b) (rows : List (Link n I (Fin b))) (e : Link n I W) :
    e∈ordered heights rows ↔ ∃ raw∈rows,inflate heights raw=e := by
  constructor
  · intro mem
    obtain ⟨i,_,found⟩ := List.mem_flatMap.mp mem
    obtain ⟨raw,atRaw,rfl⟩ := List.mem_map.mp found
    rw [BusinessIndex.bucketed_at] at atRaw
    exact ⟨raw,(List.mem_filter.mp atRaw).1,rfl⟩
  · rintro ⟨raw,mem,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨raw.height,List.mem_finRange _,List.mem_map.mpr ⟨raw,?_,rfl⟩⟩
    rw [BusinessIndex.bucketed_at]
    exact List.mem_filter.mpr ⟨mem,by simp⟩

theorem sorted [LinearOrder W] (heights : Vector W b) (rows : List (Link n I (Fin b)))
    (ascending : ∀ i j,i≤j → heights.get i≤heights.get j) :
    (ordered heights rows).Pairwise (fun a b => a.height≤b.height) := by
  let buckets := BusinessIndex.bucketed (fun e => some e.height) rows
  let emit := fun i => (buckets.get i).map (inflate heights)
  have proper {i : Fin b} {row : Link n I W} (mem : row∈emit i) : row.height=heights.get i := by
    obtain ⟨raw,found,rfl⟩ := List.mem_map.mp mem
    rw [BusinessIndex.bucketed_at] at found
    have same : raw.height=i := by simpa using (List.mem_filter.mp found).2
    exact congrArg heights.get same
  change ((List.finRange b).flatMap emit).Pairwise _
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_iff_forall_sublist.mpr
    intro x y subset
    rw [proper (subset.subset (by simp)),proper (subset.subset (by simp))]
  · apply (List.pairwise_lt_finRange b).imp
    intro i j before x hx y hy
    rw [proper hx,proper hy]
    exact ascending i j before.le

private theorem partition (rows : List (Link n I (Fin b))) :
    (∑ i : Fin b,(rows.filter (fun row => decide (row.height=i))).length)=rows.length := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have count (i : Fin b) : ((row::rows).filter (fun e => decide (e.height=i))).length=
        (rows.filter (fun e => decide (e.height=i))).length+if row.height=i then 1 else 0 := by
      by_cases eq : row.height=i <;> simp [eq]
    simp only [count,Finset.sum_add_distrib,List.length_cons,ih]
    simp

theorem count (heights : Vector W b) (rows : List (Link n I (Fin b))) :
    (ordered heights rows).length=rows.length := by
  simp only [ordered,List.length_flatMap,List.length_map,BusinessIndex.bucketed_at,Option.some.injEq]
  rw [←List.sum_toFinset _ (List.nodup_finRange b),List.toFinset_finRange]
  exact partition rows

def build (heights : Vector W b) (rows : List (Link n I (Fin b))) := NativeMergeHierarchy.build (ordered heights rows)

def Step (heights : Vector W b) (rows : List (Link n I (Fin b))) (allow : W → Prop) (x y : Fin n) : Prop :=
  ∃ e∈rows,allow (heights.get e.height) ∧ ((e.tail=x ∧ e.head=y) ∨ (e.tail=y ∧ e.head=x))

theorem arc (heights : Vector W b) (rows : List (Link n I (Fin b))) (allow : W → Prop) (x y : Fin n) :
    Arc (ordered heights rows) allow x y ↔ Step heights rows allow x y := by
  constructor
  · rintro ⟨e,mem,good,ends⟩
    obtain ⟨raw,atRaw,rfl⟩ := (ordered_mem heights rows e).mp mem
    exact ⟨raw,atRaw,good,by rcases ends with ⟨a,b⟩|⟨a,b⟩; exact .inl ⟨a.symm,b.symm⟩; exact .inr ⟨b.symm,a.symm⟩⟩
  · rintro ⟨e,mem,good,ends⟩
    refine ⟨inflate heights e,(ordered_mem heights rows _).mpr ⟨e,mem,rfl⟩,good,?_⟩
    rcases ends with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨a.symm,b.symm⟩
    · exact .inr ⟨b.symm,a.symm⟩

theorem exact [LinearOrder W] (heights : Vector W b) (rows : List (Link n I (Fin b)))
    (ascending : ∀ i j,i≤j → heights.get i≤heights.get j)
    (allow : W → Prop) (down : ∀ {x y},x≤y → allow y → allow x) (x y : Fin n) :
    Class (build heights rows) allow x y ↔ Path (Step heights rows allow) x y := by
  rw [build,NativeMergeHierarchy.build_exact _ (sorted heights rows ascending) allow down]
  exact ⟨Path.mono (fun h => (arc heights rows allow _ _).mp h),
    Path.mono (fun h => (arc heights rows allow _ _).mpr h)⟩

end UndirectedSSSP.NativeIntegerMerge
