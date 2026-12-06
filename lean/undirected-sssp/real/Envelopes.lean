import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Body envelopes used by the physical propagation inequalities. -/
namespace UndirectedSSSP.Envelopes

/-- A site contributes its budget to the right of its radius, and a unit-slope
extension to its left. A zero lower bound represents the empty input. -/
def contribution (r : ℝ) (site : ℝ × ℝ) := site.2 - max (site.1-r) 0

def envelope (r : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | x :: xs => max (contribution r x) (envelope r xs)

theorem contribution_mono_lipschitz (x : ℝ × ℝ) {r s : ℝ} (h : r ≤ s) :
    contribution r x ≤ contribution s x ∧
    contribution s x ≤ contribution r x + (s-r) := by
  unfold contribution
  rcases le_total (x.1-r) 0 with hr | hr
  · have hs : x.1-s ≤ 0 := by linarith
    rw [max_eq_right hr, max_eq_right hs]
    constructor <;> linarith
  · rw [max_eq_left hr]
    rcases le_total (x.1-s) 0 with hs | hs
    · rw [max_eq_right hs]
      constructor <;> linarith
    · rw [max_eq_left hs]
      constructor <;> linarith

theorem envelope_mono_lipschitz (xs : List (ℝ × ℝ)) {r s : ℝ} (h : r ≤ s) :
    envelope r xs ≤ envelope s xs ∧ envelope s xs ≤ envelope r xs + (s-r) := by
  induction xs with
  | nil => simp only [envelope]; constructor <;> linarith
  | cons x xs ih =>
    have hx := contribution_mono_lipschitz x h
    simp only [envelope]
    refine ⟨max_le_max hx.1 ih.1, max_le ?_ ?_⟩
    · have := le_max_left (contribution r x) (envelope r xs)
      linarith [hx.2]
    · have := le_max_right (contribution r x) (envelope r xs)
      linarith [ih.2]

theorem term_le {x : ℝ × ℝ} {xs : List (ℝ × ℝ)} (hx : x ∈ xs) (r : ℝ) :
    contribution r x ≤ envelope r xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst x
      exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem own_budget {x : ℝ × ℝ} {xs : List (ℝ × ℝ)} (hx : x ∈ xs) :
    x.2 ≤ envelope x.1 xs := by
  have := term_le hx x.1
  simpa [contribution] using this

/-- A uniform linear budget bound survives the upper envelope. -/
theorem linear_bound (xs : List (ℝ × ℝ)) {r c : ℝ}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (bound : ∀ x ∈ xs, x.2 ≤ c*x.1) : envelope r xs ≤ c*r := by
  induction xs with
  | nil => exact mul_nonneg hc hr
  | cons x xs ih =>
    have hx := bound x (by simp)
    refine max_le ?_ (ih (fun y hy => bound y (by simp [hy])))
    unfold contribution
    rcases le_total x.1 r with h | h
    · rw [max_eq_right (by linarith)]
      have hm := mul_le_mul_of_nonneg_left h hc
      linarith
    · rw [max_eq_left (by linarith)]
      have hm := mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr h)
      nlinarith

/-- For a half-sized budget, only radii up to twice r can determine a
positive value. This proves the localized upper bound by a prefix maximum. -/
theorem local_bound (xs : List (ℝ × ℝ)) {r b : ℝ} (hb : 0 ≤ b)
    (small : ∀ x ∈ xs, 2*x.2 ≤ x.1)
    (near : ∀ x ∈ xs, x.1 ≤ 2*r → x.2 ≤ b) : envelope r xs ≤ b := by
  induction xs with
  | nil => exact hb
  | cons x xs ih =>
    have hx := small x (by simp)
    refine max_le ?_ (ih (fun y hy => small y (by simp [hy]))
      (fun y hy => near y (by simp [hy])))
    unfold contribution
    by_cases h : x.1 ≤ 2*r
    · have hn := near x (by simp) h
      have hm := le_max_right (x.1-r) 0
      linarith
    · have hm := le_max_left (x.1-r) 0
      linarith

end UndirectedSSSP.Envelopes
