import ProxyCalendar
import SSSP.Addresses

/-! Monotone barriers in the static old address tree. On a same-root pair,
moving the tail earlier or the head later cannot increase its required
backward charge when node units increase towards the root. -/

namespace UndirectedSSSP.BarrierOrder

open MarkTree (Site)
open ProxyCalendar.ObservedForest (barrier Nonnegative barrier_nonneg)

def unit : MarkTree.Tree ℝ → ℝ
  | .vertex _ => 0
  | .join _ w _ => w

def HeightOrdered : MarkTree.Tree ℝ → Prop
  | .vertex _ => True
  | .join l w r => unit l ≤ w ∧ unit r ≤ w ∧ HeightOrdered l ∧ HeightOrdered r

theorem nonnegative {tree : MarkTree.Tree ℝ} (good : HeightOrdered tree) :
    0 ≤ unit tree ∧ Nonnegative tree := by
  induction tree with
  | vertex => exact ⟨le_rfl,trivial⟩
  | join l w r il ir =>
    have left := il good.2.2.1
    have right := ir good.2.2.2
    have wpos := left.1.trans good.1
    exact ⟨wpos,wpos,left.2,right.2⟩

theorem barrier_le_unit {tree : MarkTree.Tree ℝ} (good : HeightOrdered tree) (x y : Site tree) :
    barrier x y ≤ unit tree := by
  induction tree with
  | vertex => cases x; cases y; exact le_rfl
  | join l w r il ir =>
    cases x <;> cases y
    · exact (il good.2.2.1 _ _).trans good.1
    · exact (nonnegative good).1
    · exact le_rfl
    · exact (ir good.2.2.2 _ _).trans good.2.1

def Before : {tree : MarkTree.Tree ℝ} → Site tree → Site tree → Prop
  | _, .vertex _, .vertex _ => True
  | _, .left a, .left b => Before a b
  | _, .left _, .right _ => True
  | _, .right _, .left _ => False
  | _, .right a, .right b => Before a b

theorem tail_earlier {tree : MarkTree.Tree ℝ} (good : HeightOrdered tree) (x y z : Site tree)
    (order : Before x y) : barrier x z ≤ barrier y z := by
  induction tree with
  | vertex => cases x; cases y; cases z; exact le_rfl
  | join left w right il ir =>
    cases x <;> cases y <;> cases z
    · exact il good.2.2.1 _ _ _ order
    · exact le_rfl
    · exact (barrier_le_unit good.2.2.1 _ _).trans good.1
    · exact barrier_nonneg (nonnegative good.2.2.2).2 _ _
    · exact False.elim order
    · exact False.elim order
    · exact le_rfl
    · exact ir good.2.2.2 _ _ _ order

theorem head_later {tree : MarkTree.Tree ℝ} (good : HeightOrdered tree) (x y z : Site tree)
    (order : Before y z) : barrier x z ≤ barrier x y := by
  induction tree with
  | vertex => cases x; cases y; cases z; exact le_rfl
  | join left w right il ir =>
    cases x <;> cases y <;> cases z
    · exact il good.2.2.1 _ _ _ order
    · exact barrier_nonneg (nonnegative good.2.2.1).2 _ _
    · exact False.elim order
    · exact le_rfl
    · exact le_rfl
    · exact (barrier_le_unit good.2.2.2 _ _).trans good.2.1
    · exact False.elim order
    · exact ir good.2.2.2 _ _ _ order

/-- Instantiate the simultaneous-address interface on real native fibers
ordered by the depth-first order of their addresses. -/
def row {V : Type u} {tree : MarkTree.Tree ℝ} (good : HeightOrdered tree) (tail head : V)
    (origin into : Nat → Site tree) (fee : ℝ)
    (fromOrdered : ∀ {a b}, a ≤ b → Before (origin a) (origin b))
    (intoOrdered : ∀ {a b}, a ≤ b → Before (into a) (into b)) : Addresses.Row V where
  tail := tail
  head := head
  permits a b := barrier (origin a) (into b) ≤ fee
  earlier h yes := (tail_earlier good _ _ _ (fromOrdered h)).trans yes
  later h yes := (head_later good _ _ _ (intoOrdered h)).trans yes

/-- Enumerate all legal address pairs in an actual bounded fiber. -/
def register {tree : MarkTree.Tree ℝ} [DecidableLE ℝ] {p q : Nat}
    (src : Fin p → Site tree) (dst : Fin q → Site tree) (fee : ℝ) : List (Fin p × Fin q) :=
  ((List.finRange p).flatMap fun x => (List.finRange q).map fun y => (x,y)).filter
    fun (x,y) => decide (barrier (src x) (dst y) ≤ fee)

theorem register_iff {tree : MarkTree.Tree ℝ} [DecidableLE ℝ] {p q : Nat}
    (src : Fin p → Site tree) (dst : Fin q → Site tree) (fee : ℝ) (x : Fin p) (y : Fin q) :
    (x,y) ∈ register src dst fee ↔ barrier (src x) (dst y) ≤ fee := by
  rw [register,List.mem_filter]
  have all : (x,y) ∈ (List.finRange p).flatMap (fun a => (List.finRange q).map fun b => (a,b)) :=
    List.mem_flatMap.mpr ⟨x,List.mem_finRange x,List.mem_map.mpr ⟨y,List.mem_finRange y,rfl⟩⟩
  simp [all]

theorem register_size {tree : MarkTree.Tree ℝ} [DecidableLE ℝ] {p q : Nat}
    (src : Fin p → Site tree) (dst : Fin q → Site tree) (fee : ℝ) :
    (register src dst fee).length ≤ p*q := by
  unfold register
  apply (List.length_filter_le _ _).trans
  rw [List.length_flatMap]
  simp

end UndirectedSSSP.BarrierOrder
