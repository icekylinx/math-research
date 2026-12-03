import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Exact adjusted keys for passive and active motion on tight edges. -/
noncomputable section
namespace UndirectedSSSP.PhysicalPrices

def debt (m r : ℝ) : ℝ := max (m - r) 0 / 8

def passive (d r a m : ℝ) : ℝ := d - r + a / 4 - debt m r

def active (d r b m : ℝ) : ℝ := d + r - b + debt m r

theorem debt_nonneg (m r : ℝ) : 0 ≤ debt m r := by
  exact div_nonneg (le_max_right _ _) (by norm_num)

theorem native_debt {m r : ℝ} (h : m ≤ r) : debt m r = 0 := by
  simp [debt,max_eq_right (sub_nonpos.mpr h)]

theorem debt_drop {r s : ℝ} (m : ℝ) (h : r ≤ s) :
    debt m s ≤ debt m r ∧ debt m r ≤ debt m s + (s-r)/8 := by
  unfold debt
  rcases le_total m r with hm | hm
  · rw [max_eq_right (sub_nonpos.mpr hm), max_eq_right (sub_nonpos.mpr (hm.trans h))]
    constructor <;> linarith
  · rw [max_eq_left (sub_nonneg.mpr hm)]
    rcases le_total m s with hs | hs
    · rw [max_eq_right (sub_nonpos.mpr hs)]
      constructor <;> linarith
    · rw [max_eq_left (sub_nonneg.mpr hs)]
      constructor <;> linarith

/-- Monotonicity and unit Lipschitz continuity for two evaluated envelope prices. -/
def EnvelopePair (x y fx fy : ℝ) : Prop :=
  (x ≤ y → fx ≤ fy ∧ fy - fx ≤ y - x) ∧
  (y ≤ x → fy ≤ fx ∧ fx - fy ≤ x - y)

theorem passive_same {d x y w a b m : ℝ} (e : EnvelopePair x y a b)
    (lip : y ≤ x + w) (back : x ≤ y + w) :
    passive (d+w) y b m - passive d x a m ≥ 13*(w+x-y)/16 ∧
    (y ≤ x → passive (d+w) y b m - passive d x a m ≥ w) := by
  unfold passive
  rcases le_total x y with h | h
  · have he := e.1 h
    have hp := debt_drop m h
    constructor <;> intros <;> linarith
  · have he := e.2 h
    have hp := debt_drop m h
    constructor <;> intros <;> linarith

theorem active_same {d x y w b c m : ℝ} (e : EnvelopePair x y b c)
    (lip : y ≤ x + w) (back : x ≤ y + w) :
    0 ≤ active (d+w) y c m - active d x b m ∧
    (x ≤ y → 7*w/8 ≤ active (d+w) y c m - active d x b m) := by
  unfold active
  rcases le_total x y with h | h
  · have he := e.1 h
    have hp := debt_drop m h
    constructor <;> intros <;> linarith
  · have he := e.2 h
    have hp := debt_drop m h
    constructor <;> intros <;> linarith

/-- The target has native memory following a passive reset. -/
theorem passive_reset {d x y w a b m n : ℝ} (e : EnvelopePair x y a b)
    (lip : y ≤ x + w) (back : x ≤ y + w)
    (native : n ≤ y) (small : 2*y ≤ m) :
    m/16 ≤ passive (d+w) y b n - passive d x a m := by
  unfold passive
  rw [native_debt native]
  have hn := debt_nonneg m x
  have hm : (m-x)/8 ≤ debt m x := by unfold debt; linarith [le_max_left (m-x) 0]
  rcases le_total x y with h | h
  · have he := e.1 h
    linarith
  · have he := e.2 h
    linarith

/-- Native source memory following a backward reset. -/
theorem active_reset {d x y w b c m n : ℝ} (e : EnvelopePair x y b c)
    (lip : y ≤ x + w) (back : x ≤ y + w)
    (native : n ≤ x) (small : 2*x ≤ m) :
    m/16 ≤ active (d+w) y c m - active d x b n := by
  unfold active
  rw [native_debt native]
  have hn := debt_nonneg m y
  have hm : (m-y)/8 ≤ debt m y := by unfold debt; linarith [le_max_left (m-y) 0]
  rcases le_total x y with h | h
  · have he := e.1 h
    linarith
  · have he := e.2 h
    linarith

/-- Explicit slack at a high sentinel and at its early terminal.  The
constants used here are dyadic, so the tests clear their denominators. -/
theorem high_gate {d host r beta a b m : ℝ}
    (positive : 0 < r) (high : d + r/64 < host)
    (smallBeta : beta ≤ 2*r/1048576) (env : a ≤ beta) (largeEnv : b ≤ 16*r/1048576) :
    passive d r a m + 2*r/65536 ≤ host-b ∧
    passive d r a m + 2*r/65536 ≤ host-16*beta := by
  have h := debt_nonneg m r
  unfold passive
  constructor <;> linarith

/-- An exterior writer has strict slack at the first native passive record,
including the budget-ascent case. -/
theorem external_entry {d r a budget m writer gap : ℝ}
    (positive : 0 < budget) (own : budget ≤ a) (native : m ≤ r)
    (paid : writer + gap ≤ d-r+budget/8) :
    writer + gap < passive d r a m := by
  unfold passive
  rw [native_debt native]
  linarith

/-- A nonready high receipt in the current active container can be reached
by an ordinary live scalar.  The two address movements cost at most 4 a₀r. -/
theorem same_container {d r a b beta m key gap unit : ℝ}
    (positive : 0 < r) (env : a ≤ beta) (small : beta ≤ 2*r/1048576)
    (benv : b ≤ 16*r/1048576) (movement : gap+unit ≤ 4*r/65536)
    (notReady : key < passive d r a m + gap) : key + unit < d+r-b := by
  have hn := debt_nonneg m r
  unfold passive at notReady
  linarith

/-- The host wake of a low site meets its late gate upper bound and the
passive side has feasible raw data by that gate's deadline. -/
theorem low_wake {d host r a beta m : ℝ} (low : host ≤ d+r/64)
    (reverseArm : d ≤ host+r) (positive : 0 ≤ beta)
    (env : a ≤ beta) (small : beta ≤ 2*r/1048576) :
    host+16*beta ≤ d+2*r/64 ∧ passive d r a m ≤ host+16*beta := by
  have hn := debt_nonneg m r
  unfold passive
  constructor <;> linarith

end UndirectedSSSP.PhysicalPrices
