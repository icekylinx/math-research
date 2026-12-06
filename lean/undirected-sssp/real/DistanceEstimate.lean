import DyadicTable
import Mathlib.Tactic.Linarith

/-! Exact constants of the padded metric estimate in a permanent bottleneck
band. Levels increase with the diameter scale. -/
namespace UndirectedSSSP.DistanceEstimate
open UndirectedSSSP.DyadicTable (grid)

/-- The finest level at which the two sites coincide in every coarser
partition. A value equal to the number of supplied levels records no common cell. -/
def common (same : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if same n then common same n else n+1

theorem common_bound (s : Nat → Bool) (n : Nat) : common s n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold common;split <;> omega

theorem ceiling (s : Nat → Bool) (n p : Nat)
    (coarse : ∀ j, p ≤ j → j < n → s j = true) : common s n ≤ p := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [common]
    split <;> rename_i h
    · exact ih (fun j hj hk => coarse j hj (by omega))
    · by_contra! bad
      exact h (coarse n (by omega) (Nat.lt_succ_self _))

theorem shared (s : Nat → Bool) (n j : Nat) (inside : j<n) (above : common s n ≤ j) :
    s j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [common] at above
    split at above <;> rename_i h
    · by_cases eq : j=n
      · simpa [eq] using h
      · exact ih (by omega) above
    · omega

theorem grid_mono {a : ℝ} (ha : 0 ≤ a) {i j : Nat} (h : i ≤ j) : grid a i ≤ grid a j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) ha

theorem covering {a dist : ℝ} (pos : 0 ≤ a) (ha : a ≤ dist) {top : Nat} (cover : dist ≤ grid a top) :
    ∃ j ≤ top, dist ≤ grid a j ∧ grid a j ≤ 2*dist := by
  have some : ∃ j, dist ≤ grid a j := ⟨top,cover⟩
  let j := Nat.find some
  refine ⟨j,Nat.find_min' some cover,Nat.find_spec some,?_⟩
  cases eq : j with
  | zero => simpa [grid] using (show a ≤ 2*dist by linarith)
  | succ i =>
    have old : ¬ dist ≤ grid a i := Nat.find_min some (show i < j by omega)
    have grow : grid a (i+1) = 2*grid a i := by simp [grid,pow_succ];ring
    rw [grow]
    linarith [lt_of_not_ge old]

theorem estimate {a contracted physical diameter : ℝ} {top : Nat}
    (positive : 0 < a) (stretch : 1 ≤ diameter)
    (lower : a ≤ contracted) (contract : contracted ≤ physical)
    (lift : physical ≤ contracted+a) (cover : contracted ≤ grid a top)
    (same : Nat → Bool)
    (padding : ∀ j ≤ top, contracted ≤ grid a j → same j=true)
    (cell : ∀ j ≤ top, same j=true → contracted ≤ diameter*grid a j) :
    let z := 2*diameter*grid a (common same (top+1))
    physical ≤ z ∧ z ≤ 4*diameter*physical := by
  obtain ⟨p,hp,atScale,near⟩ := covering positive.le lower cover
  have jle : common same (top+1) ≤ p := ceiling _ _ _ (fun i hi ht =>
    padding i (by omega) (atScale.trans (grid_mono positive.le hi)))
  have mark := shared same (top+1) (common same (top+1)) (by omega) (le_refl _)
  have low := cell _ (jle.trans hp) mark
  have money := (grid_mono positive.le jle).trans near
  have up := mul_le_mul_of_nonneg_left (money.trans (by linarith : 2*contracted ≤ 2*physical))
    (by linarith : 0 ≤ diameter)
  constructor <;> linarith

end UndirectedSSSP.DistanceEstimate
