import SSSP.Shells
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! A shortest-path word can cross local multiplicative grids with different
origins. Only two adjacent native levels are needed on each uninterrupted run. -/
namespace UndirectedSSSP.MultiGrid
open UndirectedSSSP.Shells

/-- A shape condition on every contiguous subword. -/
def NoPeak (r : Nat → ℝ) (k : ℝ) (last : Nat) : Prop :=
  ∀ i j u, i ≤ j → j ≤ u → u ≤ last → r j ≤ k * max (r i) (r u)

def minimizer {D : Type u} [LinearOrder D] (r : Nat → D) : Nat → Nat
  | 0 => 0
  | n+1 => let i := minimizer r n; if r i ≤ r (n+1) then i else n+1

theorem minimizer_spec {D : Type u} [LinearOrder D] (r : Nat → D) (n : Nat) :
    minimizer r n ≤ n ∧ ∀ i ≤ n, r (minimizer r n) ≤ r i := by
  induction n with
  | zero =>
    refine ⟨Nat.le_refl _, ?_⟩
    intro i hi
    have h : i = 0 := by omega
    simp [h,minimizer]
  | succ n ih =>
    simp only [minimizer]
    split <;> rename_i h
    · refine ⟨by omega,?_⟩
      intro i hi
      by_cases z : i ≤ n
      · exact ih.2 i z
      · have eq : i = n+1 := by omega
        simpa [eq] using h
    · refine ⟨by omega,?_⟩
      intro i hi
      by_cases z : i ≤ n
      · exact le_trans (le_of_lt (lt_of_not_ge h)) (ih.2 i z)
      · have eq : i = n+1 := by omega
        simp [eq]

theorem halves {r : Nat → ℝ} {k : ℝ} {last : Nat} (np : NoPeak r k last) :
    let pivot := minimizer r last
    (∀ i j, i ≤ j → j ≤ pivot → r j ≤ k*r i) ∧
    (∀ i j, pivot ≤ i → i ≤ j → j ≤ last → r i ≤ k*r j) := by
  have h := minimizer_spec r last
  constructor
  · intro i j hij hj
    simpa only [max_eq_left (h.2 i (hij.trans (hj.trans h.1)))] using
      np i j (minimizer r last) hij hj h.1
  · intro i j hi hij hj
    simpa only [max_eq_right (h.2 j hj)] using np (minimizer r last) i j hi hij hj

/-- Local grids are specified only at positive prices. -/
structure Grid (C : Type u) (r : Nat → ℝ) (k : ℝ) where
  owner : Nat → C
  base : C → ℝ
  level : Nat → Nat
  basePositive : ∀ c, 0 < base c
  lower : ∀ i, 0 < r i → base (owner i)*k^(level i) ≤ r i
  upper : ∀ i, 0 < r i → r i < base (owner i)*k^(level i+1)

theorem grid_gap {C : Type u} {r k} (g : Grid C r k) (hk : 1 ≤ k) {i j : Nat}
    (hi : 0 < r i) (hj : 0 < r j) (same : g.owner i = g.owner j)
    (gap : g.level i + 2 ≤ g.level j) : k*r i < r j := by
  have pos : 0 < k := by linarith
  have low := g.lower j hj
  rw [←same] at low
  have hi' := mul_lt_mul_of_pos_right (g.upper i hi) pos
  have pow : k^(g.level i+2) ≤ k^(g.level j) := pow_le_pow_right₀ hk gap
  have up := mul_le_mul_of_nonneg_left pow (g.basePositive (g.owner i)).le
  rw [pow_succ k (g.level i+1),←mul_assoc] at up
  simpa only [mul_comm k (r i)] using hi'.trans_le (up.trans low)

theorem inward_memory {C : Type u} {r k last} (g : Grid C r k) (hk : 1 ≤ k)
    (np : NoPeak r k last) (s n : Nat) (finish : s+n ≤ minimizer r last)
    (run : ∀ j ≤ n, g.owner (s+j) = g.owner s ∧ 0 < r (s+j)) :
    let f := fun j => g.level (s+j)
    low f n ≤ f n ∧ f n ≤ low f n + 1 := by
  let f := fun j => g.level (s+j)
  let i := firstMin f n
  have hs : i ≤ n := (firstMin_spec f n).1
  have him := run i hs
  have hnm := run n (Nat.le_refl _)
  refine ⟨(firstMin_spec f n).2 n (Nat.le_refl _),?_⟩
  change g.level (s+n) ≤ g.level (s+i) + 1
  by_contra! fail
  exact (not_lt_of_ge ((halves np).1 (s+i) (s+n) (by omega) finish))
    (grid_gap g hk him.2 hnm.2 (him.1.trans hnm.1.symm) (by omega))

theorem outward_memory {C : Type u} {r k last} (g : Grid C r k) (hk : 1 ≤ k)
    (np : NoPeak r k last) (s n : Nat) (start : minimizer r last ≤ s)
    (finish : s+n ≤ last) (run : ∀ j ≤ n, g.owner (s+j) = g.owner s ∧ 0 < r (s+j)) :
    high g.level s n ≤ g.level (s+n) + 1 := by
  obtain ⟨j,lo,hi,att⟩ := high_attained g.level s n
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le lo
  have zi := run z (by omega)
  have ni := run n (Nat.le_refl _)
  rw [att]
  by_contra! fail
  exact (not_lt_of_ge ((halves np).2 (s+z) (s+n) (by omega) hi finish))
    (grid_gap g hk ni.2 zi.2 (ni.1.trans zi.1.symm) (by omega))

/-- On a change of grid by a far edge the memory can reset in its current
direction. This proof never compares or aligns the two owners' origin prices. -/
theorem far_inward {r k last} (np : NoPeak r k last) {i : Nat}
    (early : i+1 ≤ minimizer r last)
    (far : k*r i < r (i+1) ∨ k*r (i+1) < r i) : k*r (i+1) < r i :=
  far.resolve_left (not_lt_of_ge ((halves np).1 i (i+1) (by omega) early))

theorem far_outward {r k last} (np : NoPeak r k last) {i : Nat}
    (late : minimizer r last ≤ i) (finish : i+1 ≤ last)
    (far : k*r i < r (i+1) ∨ k*r (i+1) < r i) : k*r i < r (i+1) :=
  far.resolve_right (not_lt_of_ge ((halves np).2 i (i+1) late (by omega) finish))

theorem zero_between {r k last} (np : NoPeak r k last) {x y z : Nat}
    (xy : x ≤ y) (yz : y ≤ z) (endOk : z ≤ last) (hx : r x = 0) (hz : r z = 0)
    (nonnegative : 0 ≤ r y) : r y = 0 := by
  have h := np x y z xy yz endOk
  simpa [hx,hz] using le_antisymm h (by simpa [hx,hz] using nonnegative)

end UndirectedSSSP.MultiGrid
