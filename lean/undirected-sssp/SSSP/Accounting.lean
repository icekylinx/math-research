import Std

/-! Integer parameters and the final summation of the work bounds. -/
namespace UndirectedSSSP.Accounting

/-- Positive bit length. Its value at zero is one. -/
def bits (n : Nat) := n.log2 + 1

/-- The argument of the first logarithm is at least two. -/
def iterBits : Nat → Nat → Nat
  | 0, n => n + 2
  | i + 1, n => bits (iterBits i n)

def T (n : Nat) := iterBits 3 n
def L (n : Nat) := iterBits 4 n
def blockSize (n : Nat) := 2 ^ L n

theorem bits_pos (n : Nat) : 0 < bits n := Nat.zero_lt_succ _

theorem bits_le {n : Nat} (h : 0 < n) : bits n ≤ n := by
  by_cases h₄ : 4 ≤ n
  · unfold bits
    rw [Nat.log2_def, ite_eq_left (by omega : 2 ≤ n)]
    have := Nat.log2_le_self (n / 2)
    omega
  · have cases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases cases with h | h | h <;> subst n <;> decide

theorem iter_pos (i n : Nat) : 0 < iterBits i n := by
  cases i with
  | zero => simp [iterBits]
  | succ i => exact bits_pos _

theorem iter_le (i n : Nat) : iterBits i n ≤ n + 2 := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans (bits_le (iter_pos i n)) ih

theorem block_bounds (n : Nat) : T n < blockSize n ∧ blockSize n ≤ 2 * T n := by
  change T n < 2 ^ ((T n).log2 + 1) ∧ 2 ^ ((T n).log2 + 1) ≤ 2 * T n
  constructor
  · exact Nat.lt_log2_self
  · rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.ne_of_gt (iter_pos 3 n)))

theorem block_even (n : Nat) : ∃ b, blockSize n = 2 * b := by
  refine ⟨2 ^ (T n).log2, ?_⟩
  change 2 ^ ((T n).log2 + 1) = 2 * 2 ^ (T n).log2
  rw [Nat.pow_succ, Nat.mul_comm]

theorem block_log (n : Nat) : (blockSize n).log2 = L n := Nat.log2_two_pow

theorem local_log (n : Nat) : (2 + blockSize n + blockSize n).log2 ≤ L n + 2 := by
  have hp : 0 < blockSize n := Nat.pow_pos (by decide)
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt (by omega)).2
  change 2 + blockSize n + blockSize n < 2 ^ (L n + 2 + 1)
  simp only [Nat.pow_succ]
  change 2 + blockSize n + blockSize n < blockSize n * 2 * 2 * 2
  omega

/-- The independent-root fees in the common unit of a block size. -/
theorem root_charge (n q : Nat) (hq : q ≤ 1 + 2 * (n / blockSize n)) :
    q * blockSize n ≤ 4 * n + 4 := by
  have h := Nat.mul_le_mul_right (blockSize n) hq
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h
  have hd := Nat.div_mul_le_self n (blockSize n)
  have ht := (block_bounds n).2
  have hn : T n ≤ n + 2 := iter_le 3 n
  omega

/-- A unit-coefficient version. Absolute constants multiply the final bound. -/
theorem total_charge (m n q : Nat) (hn : 0 < n)
    (hq : q ≤ 1 + 2 * (n / blockSize n)) :
    m + n * (L n + (2 + blockSize n + blockSize n).log2) +
      q * (T n + blockSize n + (2 + blockSize n).log2) ≤
    32 * (m + n * L n) := by
  have hl : 1 ≤ L n := iter_pos 4 n
  have ht := block_bounds n
  have hc := root_charge n q hq
  have h₁ := Nat.mul_le_mul_left n (local_log n)
  have h₂ := Nat.mul_le_mul_left n hl
  simp only [Nat.mul_add, Nat.mul_one] at h₁ h₂ ⊢
  have hs : (2 + blockSize n).log2 ≤ blockSize n + 1 := by
    have hh := bits_le (n := 2 + blockSize n) (by omega)
    unfold bits at hh
    omega
  have h₃ := Nat.mul_le_mul_left q (show T n + blockSize n + (2 + blockSize n).log2
    ≤ 3 * blockSize n from by omega)
  rw [Nat.mul_left_comm q 3] at h₃
  simp only [Nat.mul_add] at h₃
  omega

end UndirectedSSSP.Accounting
