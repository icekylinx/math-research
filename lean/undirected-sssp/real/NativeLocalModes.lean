import NativeDistortionScale

/-! The actual two size tests of the bounded-distortion local compiler.
The finite sixty-fourth-power branch has an absolute logarithmic bound.
Only these two base branches use a full ordering of the retained MST. -/
noncomputable section
namespace UndirectedSSSP.NativeLocalModes
open scoped NNReal
open Accounting (bits)
open OriginalSSSP (Edges)
variable {n m : Nat}
inductive Mode where
  | distortion | finite | recursive
  deriving DecidableEq

def mode (v j : Nat) :=
  if v≤2^(16*(j+5)) then Mode.distortion else if v≤2*(bits (v+2))^64 then .finite else .recursive

theorem large (v j : Nat) : mode v j=.recursive ↔ 2^(16*(j+5))<v ∧ 2*(bits (v+2))^64<v := by
  by_cases a : v≤2^(16*(j+5)) <;> by_cases b : v≤2*(bits (v+2))^64 <;> simp [mode,a,b]; omega

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 8192 in
private theorem grows (j : Nat) (high : 1024≤j) : 2*(j+1)^64+2<2^j := by
  induction j,high using Nat.le_induction with
  | base => decide
  | succ j above ih =>
    have scaled := Nat.pow_le_pow_left (show 127*(j+2)≤128*(j+1) by omega) 64
    rw [Nat.mul_pow,Nat.mul_pow] at scaled
    norm_num at scaled
    have next : (j+2)^64≤2*(j+1)^64 := by omega
    rw [Nat.pow_succ 2 j]
    change 2*(j+2)^64+2<2^j*2
    omega

theorem finite_bits (v : Nat) (small : v≤2*(bits (v+2))^64) : bits v≤1024 := by
  have range : (v+2).log2<1024 := by
    by_contra! high
    have bad := grows _ high
    have attained := Nat.log2_self_le (show v+2≠0 by omega)
    unfold bits at small
    omega
  by_cases z : v=0
  · simp [bits,z]
  · have lb := (Nat.le_log2 (show v+2≠0 by omega)).mpr ((Nat.log2_self_le z).trans (show v≤v+2 by omega))
    unfold bits; omega

theorem base_comparisons (es : Edges n m) (j : Nat) (base : mode n j≠.recursive) :
    (NativeLocalBase.order es).2≤n*(1024+16*(j+5)) := by
  by_cases first : n≤2^(16*(j+5))
  · exact (NativeLocalBase.distorted_sort es j first).trans (Nat.mul_le_mul_left _ (by omega))
  · have small : n≤2*(bits (n+2))^64 := by
      by_contra h
      exact base ((large n j).mpr ⟨lt_of_not_ge first,lt_of_not_ge h⟩)
    exact (NativeLocalBase.compares es (NativeLocalBase.size es)).trans (Nat.mul_le_mul_left _ ((finite_bits n small).trans (by omega)))

theorem nontiny {v j : Nat} (large : 2^(16*(j+5))<v) : 4*2^j≤v ∧ 2≤v := by
  have lo : 4*2^j≤2^(16*(j+5)) := by
    rw [show (4:Nat)=2^2 from rfl,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pos := Nat.two_pow_pos j
  omega

theorem ordinary_scale {v j : Nat} (big : 2^(16*(j+5))<v) : 4*((2:ℝ)^j)*((v-1:Nat):ℝ)≤(v:ℝ)^3 := by
  obtain ⟨mul,large⟩ := nontiny big
  have one : 1≤v := by omega
  have mid := Nat.mul_le_mul mul (Nat.sub_le v 1)
  have high : v*v≤v^3 := by
    calc
      _ = v^2*1 := by ring
      _ ≤ v^2*v := Nat.mul_le_mul_left _ one
      _ = _ := by ring
  exact_mod_cast mid.trans high

end UndirectedSSSP.NativeLocalModes
