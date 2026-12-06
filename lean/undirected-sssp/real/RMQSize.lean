import EulerRMQ
import SSSP.Accounting
import Mathlib.Tactic.Ring

/-! Linear setup bounds for the actual shape and macro tables. Every query
requires at most two shape lookups and one overlapping-range lookup. -/
namespace UndirectedSSSP.RMQSize
open EulerRMQ

def size (n : Nat) := max 1 (n.log2/4)

theorem small (n : Nat) : 0<size n ∧ size n≤n+1 := by
  have a := Nat.log2_le_self n
  have b := Nat.div_le_self n.log2 4
  unfold size;omega

theorem step_le (s : Nat) : s+1≤2^s := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ];omega

theorem shapes (n : Nat) : 2^(size n)*(size n+1)^2≤8*(n+1) := by
  let s := size n
  by_cases tiny : n.log2/4=0
  · have eq : s=1 := by simp [s,size,tiny]
    change 2^s*(s+1)^2≤_
    rw [eq];omega
  · have eq : s=n.log2/4 := Nat.max_eq_right (by omega)
    have lim : 3*s≤n.log2 := by omega
    have nz : n≠0 := by rintro rfl; simp at tiny
    have p := step_le s
    have squares : (s+1)^2≤(2^s)^2 := Nat.pow_le_pow_left p 2
    calc
      _ ≤ 2^s*(2^s)^2 := Nat.mul_le_mul_left _ squares
      _ = 2^(3*s) := by rw [←Nat.pow_mul,←Nat.pow_add];congr 1;omega
      _ ≤ 2^n.log2 := Nat.pow_le_pow_right (by decide) lim
      _ ≤ n := Nat.log2_self_le nz
      _ ≤ _ := by omega

theorem population (n : Nat) : chunks n (size n)*size n≤2*(n+1) := by
  have lim := Nat.div_mul_le_self n (size n)
  have bound := (small n).2
  unfold chunks;rw [Nat.succ_mul];omega

theorem macro_height (n : Nat) : (chunks n (size n)).log2+1≤9*size n := by
  let s := size n
  have cp : 0<chunks n s := Nat.zero_lt_succ _
  have nbound := Nat.div_le_self n s
  have less : chunks n s≤2^(n.log2+1) := by
    unfold chunks
    have := Nat.lt_log2_self (n:=n)
    omega
  have power := Nat.log2_self_le (Nat.ne_of_gt cp)
  have ln : (chunks n s).log2 ≤ n.log2+1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_trans power less)
  have low : n.log2/4≤s := Nat.le_max_right _ _
  have sp := (small n).1
  change 0<s at sp
  change (chunks n s).log2+1≤9*s
  omega

theorem macro_rows (n : Nat) : chunks n (size n)*((chunks n (size n)).log2+1)≤18*(n+1) := by
  exact (Nat.mul_le_mul_left _ (macro_height n)).trans ((by
    rw [show chunks n (size n)*(9*size n)=9*(chunks n (size n)*size n) by ring]
    exact (Nat.mul_le_mul_left 9 (population n)).trans_eq (by ring)) :
    chunks n (size n)*(9*size n)≤18*(n+1))

/-- Counts the rectangular rows materialized by each loop in the static build:
shape profile and argmin sweeps, sign assembly, block minima, and macro rows. -/
def setupCells (n : Nat) :=
  let s := size n
  let b := chunks n s
  2^s*((s+1)+(s+1)^2)+b*(s+1)+b+b*(b.log2+1)

theorem linear (n : Nat) : setupCells n≤40*(n+1) := by
  let s := size n
  let b := chunks n s
  have S := shapes n
  have P := population n
  have M := macro_rows n
  change 2^s*(s+1)^2≤8*(n+1) at S
  change b*s≤2*(n+1) at P
  change b*(b.log2+1)≤18*(n+1) at M
  have sp : 0<s := (small n).1
  have sq : s+1≤(s+1)^2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have f := Nat.mul_le_mul_left (2^s) sq
  have bp : b≤b*s := Nat.le_mul_of_pos_right b sp
  change 2^s*((s+1)+(s+1)^2)+b*(s+1)+b+b*(b.log2+1)≤40*(n+1)
  rw [Nat.mul_add (2^s),Nat.mul_succ b s]
  omega

theorem index (v : Nat → Int) (n l r : Nat) (unit : SignBlocks.UnitSteps v n)
    (lr : l≤r) (rn : r<n) :
    RangeMin.Attains v l (r+1) (query v (build v n (size n)) l r) ∧ setupCells n≤40*(n+1) :=
  ⟨correct v n (size n) l r unit (small n).1 lr rn,linear n⟩

end UndirectedSSSP.RMQSize
