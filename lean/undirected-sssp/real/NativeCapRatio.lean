import NativeAtomCeilings

/-! Uniform physical constants survive the actual finite cap. The
outer rate is epsilon/32 and the local planning rate is epsilon/5. -/
noncomputable section
namespace UndirectedSSSP.NativeCapRatio
open scoped NNReal

theorem defining (ε price bottom cost : ℝ≥0) (cheap : cost<price) (rounded : price/2<bottom) :
    (ε/5)*cost≤13*((ε/32)*bottom) := by
  have low : (cost:ℝ)<(price:ℝ) := by exact_mod_cast cheap
  have high : (price:ℝ)/2<(bottom:ℝ) := by exact_mod_cast rounded
  have two : (cost:ℝ)≤2*(bottom:ℝ) := by linarith
  have scaled := mul_le_mul_of_nonneg_left two ε.coe_nonneg
  have positive := mul_nonneg ε.coe_nonneg bottom.coe_nonneg
  apply NNReal.coe_le_coe.mp
  push_cast
  nlinarith only [scaled,positive]

theorem relative {rate cost height cap D : ℝ} (positive : 0<rate) (nonnegative : 0≤cost)
    (one : 1≤D) (scaled : height=rate*cost) (bounded : height≤D*cap) :
    cost≤(D/rate)*min height cap := by
  by_cases low : height≤cap
  · rw [min_eq_left low,scaled]
    calc
      cost≤D*cost := le_mul_of_one_le_left nonnegative one
      _=(D/rate)*(rate*cost) := by field_simp
  · rw [min_eq_right (le_of_not_ge low)]
    have paid : cost≤D*cap/rate := (le_div_iff₀ positive).mpr (by rw [mul_comm,←scaled];exact bounded)
    exact paid.trans_eq (by ring)

theorem leg {rate cost height cap D F quote : ℝ} (positive : 0<rate) (nonnegative : 0≤cost)
    (one : 1≤D) (scaled : height=rate*cost) (bounded : height≤D*cap) (factor : 0≤F)
    (paid : quote≤F*cost) : quote≤(F*D/rate)*min height cap := by
  have limit := mul_le_mul_of_nonneg_left (relative positive nonnegative one scaled bounded) factor
  exact (paid.trans limit).trans_eq (by ring)

end UndirectedSSSP.NativeCapRatio
