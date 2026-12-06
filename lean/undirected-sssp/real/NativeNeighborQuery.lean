import NativeNearTables

/-! A newly discovered near neighbor uses its already placed parent's
integer and at most three comparisons in its component's shared array. -/
noncomputable section
namespace UndirectedSSSP.NativeNeighborQuery

open scoped NNReal
open NativeNearComponents NativeNearTables
open NativeRadialEnvelope (Directed)
variable {n m : Nat} (q : Input n m)

def checked (grid : Array ℝ≥0) (x : ℝ≥0) (hint : Nat) :=
  let start := hint-2
  DyadicTable.locate grid 0 x start (hint+2-start)

theorem comparisons (grid : Array ℝ≥0) (x : ℝ≥0) (hint : Nat) : (checked grid x hint).2≤3 := by
  apply (DyadicTable.comparisons ..).trans
  have few : hint+2-(hint-2)≤4 := by omega
  generalize hint+2-(hint-2)=w at *
  have cases : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide

def query :=
  let a := tables q
  let names := (parts q).2.owner
  let radius := q.radius
  fun x hint => checked (a.get (names.get x)) (radius.get x) hint

theorem exact (hp : 0<q.exponent) {x y} (step : Directed (links q) x y) :
    (query q y (ideal q hp x)).1=ideal q hp y := by
  let h := ideal q hp x
  let lo := h-2
  let w := h+2-lo
  let read := fun i : Nat => (((tables q).get (block q y))[i]?).getD 0
  let a := base q (block q y)
  let L := ideal q hp y
  let found := DyadicTable.predecessor read (r q y) lo w
  have bounds : lo≤L ∧ L≤h+2 := by
    have up := neighbors q hp step
    have down := neighbors q hp (mirror q step)
    dsimp [lo,h,L]; omega
  have cap : h+2 ≤ 2*((groups q).get (block q y)).length := by
    rw [←adjacent q step]
    exact index_bound q hp x
  have value (i) (hi : i≤h+2) : read i=a*(k q)^i := NativeNearTables.read q _ i (hi.trans cap)
  have pos := ((directed q x y).mp step).choose_spec.2.2.2.1
  have floor := brackets q hp y pos
  change a*(k q)^L≤r q y ∧ r q y<a*(k q)^(L+1) at floor
  have monotone (i j : Nat) (hij : i≤j) : a*(k q)^i≤a*(k q)^j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (factor q hp).le hij) zero_le
  have start : read lo≤r q y := (value lo (bounds.1.trans bounds.2)) ▸ (monotone lo L bounds.1).trans floor.1
  have rule := DyadicTable.predecessor_spec read (r q y) lo w start
  change lo≤found.1 ∧ found.1≤lo+w ∧ read found.1≤r q y ∧ (found.1=lo+w ∨ r q y<read (found.1+1)) at rule
  have count : lo+w=h+2 := by dsimp [lo,w]; omega
  rw [count] at rule
  have below : found.1≤L := by
    by_contra h
    have price := rule.2.2.1
    rw [value _ rule.2.1] at price
    exact floor.2.not_ge ((monotone _ _ (by omega : L+1≤found.1)).trans price)
  have above : L≤found.1 := by
    rcases rule.2.2.2 with stop | next
    · omega
    · by_contra less
      have lower : found.1+1≤L := by omega
      rw [value _ (lower.trans bounds.2)] at next
      exact next.not_ge ((monotone _ _ lower).trans floor.1)
  exact le_antisymm below above

end UndirectedSSSP.NativeNeighborQuery
