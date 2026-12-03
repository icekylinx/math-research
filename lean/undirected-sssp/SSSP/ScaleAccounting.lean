import SSSP.Accounting
import SSSP.LocalCosts

/-! Explicit integer absorption of polylogarithmic preprocessing, including
the additive fixed-power term, the number of coarse vertices and the prices
paid for locating sparse failures. -/
namespace UndirectedSSSP.ScaleAccounting
open UndirectedSSSP.Accounting

theorem linear_le_pow (u : Nat) : u+1≤2^u := by
  induction u with
  | zero => decide
  | succ u ih => rw [Nat.pow_succ];omega

/-- Dividing the exponent into d groups gives a short elementary polynomial
versus exponential estimate with a uniform explicit constant. -/
theorem polynomial (k d : Nat) (pos : 0<d) : k^d ≤ d^d*2^k := by
  have lower := Nat.div_add_mod k d
  have rem := Nat.mod_lt k pos
  have crude : k≤d*(k/d+1) := by rw [Nat.mul_succ];omega
  have split := Nat.mul_le_mul_left d (linear_le_pow (k/d))
  have small : (k/d)*d≤k := Nat.div_mul_le_self k d
  calc
    k^d ≤ (d*2^(k/d))^d := Nat.pow_le_pow_left (Nat.le_trans crude split) _
    _ = d^d*2^((k/d)*d) := by rw [Nat.mul_pow,Nat.pow_mul]
    _ ≤ d^d*2^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) small)

theorem power_bits (n d : Nat) (pos : 0<d) (nn : 0<n) :
    (bits n)^d ≤ (2*d^d)*n := by
  have exp : 2^(bits n)≤2*n := by
    unfold bits
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.ne_of_gt nn))
  calc
    _ ≤ d^d*2^(bits n) := polynomial _ _ pos
    _ ≤ d^d*(2*n) := Nat.mul_le_mul_left _ exp
    _ = _ := by rw [Nat.mul_left_comm,←Nat.mul_assoc]

theorem coarse_preprocessing (n lambda p cap build multiplicity : Nat) (positive : 0<lambda)
    (small : p≤multiplicity*(1+n/lambda^cap)) (scale : build≤cap) :
    (p+1)*lambda^build ≤ (multiplicity+1)*lambda^build+multiplicity*n := by
  have unit := Nat.pow_le_pow_right positive scale
  have core := Nat.le_trans (Nat.mul_le_mul_left (n/lambda^cap) unit) (Nat.div_mul_le_self n (lambda^cap))
  have bound := Nat.mul_le_mul_right (lambda^build) (Nat.succ_le_succ small)
  calc
    _ ≤ (multiplicity*(1+n/lambda^cap)+1)*lambda^build := bound
    _ = (multiplicity+1)*lambda^build+multiplicity*((n/lambda^cap)*lambda^build) := by
      simp [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left multiplicity core) _

theorem dictionary (n p m c : Nat) (small : p≤c*(1+n/(bits (n+2))^64)) :
    m+(p+1)*(bits (n+2))^23 ≤ m+((c+1)*(2*23^23))*(n+2)+c*n := by
  have coarse := coarse_preprocessing n _ p 64 23 c (bits_pos _) small (by decide)
  have extra := Nat.mul_le_mul_left (c+1) (power_bits (n+2) 23 (by decide) (by omega))
  rw [←Nat.mul_assoc] at extra
  omega

theorem failure_scans (m lambda d p : Nat) (large : lambda^3≤d) :
    (p+m/d)*lambda^3 ≤ p*lambda^3+m := by
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left _ large) (Nat.div_mul_le_self m d)) _

end UndirectedSSSP.ScaleAccounting
