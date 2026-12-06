import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import SSSP.ProtectedWalk

/-! Concrete specialization of the ordered length model to nonnegative reals. -/
namespace UndirectedSSSP.RealWeights
open scoped NNReal
open UndirectedSSSP.Hardening UndirectedSSSP.Protected

instance : Length ℝ≥0 where
  toZero := inferInstance
  toAdd := inferInstance
  toLE := inferInstance
  refl := le_refl
  trans := le_trans
  total := le_total
  nonneg := fun _ => zero_le
  zero_add := zero_add
  add_zero := add_zero
  assoc := add_assoc
  comm := add_comm
  add_mono := fun h₁ h₂ => add_le_add h₁ h₂
  cancel := fun h => le_of_add_le_add_right h

/-- The actual low-site test used by the physical algorithm entails the
abstract host premise for every real input, with no strict-inequality case. -/
theorem low_hook {V : Type*} (d r : V → ℝ≥0) (x y : V) (w : ℝ≥0)
    (hard : r x = 0) (nearest : r y = w)
    (low : 64 * d x ≤ 64 * d y + w) : Step d r x w y := by
  apply Step.hook x y w hard nearest
  unfold triple
  exact_mod_cast (show ((d x : ℝ) + d x + d x) ≤
      ((d y : ℝ) + d y + d y) + w by
    have h : 64 * (d x : ℝ) ≤ 64 * (d y : ℝ) + (w : ℝ) := by exact_mod_cast low
    have hw : (0 : ℝ) ≤ (w : ℝ) := w.property
    linarith only [h, hw])

theorem real_word_distortion {V : Type*} {d r : V → ℝ≥0} {s x : V}
    {length separation : ℝ≥0} (p : Walk (Step d r) s x length)
    (ds : d x ≤ d s + separation) (rs : r x ≤ r s + separation) :
    length ≤ 5 * separation := by
  have h := fivefold p ds rs
  convert h using 1
  unfold five triple twice
  ring

end UndirectedSSSP.RealWeights
