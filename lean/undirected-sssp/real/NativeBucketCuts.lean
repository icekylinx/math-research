import NativeBucketHierarchy
import ReferenceGateWindows

/-! At any stored boundary, a globally registered predecessor preserves
the strict cut on the attained shadow link. -/
namespace UndirectedSSSP.NativeBucketCuts

open scoped NNReal
open Bottleneck (Path)
open NativeBucketHierarchy (Registered atHeight)
open ReferenceGateWindows (Windows GlobalPred)

variable {n q e names : Nat}

theorem strict_boundary (table : Windows names) {i : Nat} {price : ℝ≥0}
    (registered : GlobalPred table i price) (boundary : Fin table.values.size) :
    table.value i < table.value boundary.val ↔ price < table.value boundary.val := by
  constructor
  · intro strict
    let floor : Fin table.values.size := ⟨i,lt_trans (Nat.lt_succ_self _) registered.1⟩
    let next : Fin table.values.size := ⟨i + 1,registered.1⟩
    have advance : i < boundary.val := by
      by_contra! le
      have eq := table.ascending boundary floor le
      rw [←table.value_at boundary,←table.value_at floor] at eq
      exact not_lt_of_ge eq strict
    have upper := table.ascending next boundary (Nat.succ_le_of_lt advance)
    rw [←table.value_at next,←table.value_at boundary] at upper
    exact registered.2.2.1.trans_le upper
  · intro strict
    exact registered.2.1.trans_lt strict

def heights (table : Windows names) : Vector ℝ≥0 table.values.size := ⟨table.values,rfl⟩

theorem ascending (table : Windows names) (i j : Fin table.values.size) (le : i ≤ j) :
    (heights table).get i ≤ (heights table).get j :=
  table.ascending i j le

theorem read (table : Windows names) (slot : Fin table.values.size) :
    (heights table).get slot = table.value slot.val := (table.value_at slot).symm

def AttainedArc {b : Nat} (events : List (Registered n q e b))
    (allow : ℝ≥0 → Prop) (x y : Fin (n + q)) : Prop :=
  ∃ row ∈ events, allow row.1.price ∧
    ((x = row.1.tail ∧ y = row.1.head) ∨ (x = row.1.head ∧ y = row.1.tail))

theorem arc_exact (table : Windows names) (events : List (Registered n q e table.values.size))
    (pred : ∀ r ∈ events, GlobalPred table r.2.val r.1.price) (boundary : Fin table.values.size)
    (x y : Fin (n + q)) :
    atHeight (heights table) events (· < table.value boundary.val) x y ↔
      AttainedArc events (· < table.value boundary.val) x y := by
  constructor
  · rintro ⟨r,mem,h,ends⟩
    rw [read] at h
    exact ⟨r,mem,(strict_boundary table (pred r mem) boundary).1 h,ends⟩
  · rintro ⟨r,mem,h,ends⟩
    refine ⟨r,mem,?_,ends⟩
    rw [read]
    exact (strict_boundary table (pred r mem) boundary).2 h

theorem forest_strict (table : Windows names) (events : List (Registered n q e table.values.size))
    (pred : ∀ r ∈ events, GlobalPred table r.2.val r.1.price) (boundary : Fin table.values.size)
    (x y : Fin (n + q)) :
    NativeMergeHierarchy.Class (NativeBucketHierarchy.build (heights table) events)
      (· < table.value boundary.val) x y ↔
      Path (AttainedArc events (· < table.value boundary.val)) x y := by
  rw [NativeBucketHierarchy.build_exact (heights table) events (ascending table) _
    (fun h t => h.trans_lt t)]
  exact ⟨Path.mono (fun h => (arc_exact table events pred boundary _ _).1 h),
    Path.mono (fun h => (arc_exact table events pred boundary _ _).2 h)⟩

end UndirectedSSSP.NativeBucketCuts
