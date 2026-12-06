import NativeGateCatalog

/-! A count-only bound on the dyadic height of every actual positive
window. No real logarithm, floor, or guessed price exponent is evaluated. -/
noncomputable section
namespace UndirectedSSSP.NativeGateHeight
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRadialCompiler (parameters distortion radial)
open NativeWideRows (exponent)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size

def branchBits (n : Nat) := Accounting.bits (Accounting.bits (n+2))
def dictionaryBits := Accounting.bits (CoarseDictionary.width (NativeRadialCompiler.referenceGraph q).selection.pivots.length (NativeGateNames.batch q).count)
def geometric (n : Nat) := 4*exponent n+(parameters n).block+64*branchBits n+5
def macroHeight := 55+(parameters N).block+64*branchBits N+10*dictionaryBits q
def height := geometric N+macroHeight q

theorem bits_power (a : Nat) : (a:ℝ≥0)≤2^Accounting.bits a := by
  exact_mod_cast (Nat.lt_log2_self (n:=a)).le

theorem cap_power (n : Nat) : (ReferencePivots.cap n:ℝ≥0)≤2^(64*branchBits n) := by
  calc
    _ = (Accounting.bits (n+2):ℝ≥0)^64 := by push_cast; rfl
    _ ≤ ((2:ℝ≥0)^branchBits n)^64 := by gcongr; exact bits_power _
    _ = _ := by rw [←pow_mul]; congr 1; omega

theorem block_power (n : Nat) : ((parameters n).block:ℝ≥0)≤2^(parameters n).block := by
  exact_mod_cast (Nat.lt_two_pow_self (n:=(parameters n).block)).le

private theorem three_add_one {t : ℝ≥0} (positive : 1≤t) : 3*t+1≤4*t := by
  calc
    _ ≤ 3*t+t := add_le_add le_rfl positive
    _ = _ := by ring

theorem distortion_power (n : Nat) : distortion n≤2^((parameters n).block+2) := by
  have positive : (1:ℝ≥0)≤(parameters n).block := by exact_mod_cast (parameters n).blockPositive
  calc
    _ ≤ 4*((parameters n).block:ℝ≥0) := three_add_one positive
    _ ≤ 4*(2:ℝ≥0)^(parameters n).block := mul_le_mul_of_nonneg_left (block_power n) zero_le
    _ = _ := by rw [pow_add]; norm_num; ring

theorem arm_power (n : Nat) : distortion n*(ReferencePivots.cap n:ℝ≥0)+2≤
    2^((parameters n).block+3+64*branchBits n) := by
  let a := (parameters n).block+2+64*branchBits n
  have product : distortion n*(ReferencePivots.cap n:ℝ≥0)≤2^a := by
    calc
      _ ≤ (2:ℝ≥0)^((parameters n).block+2)*2^(64*branchBits n) := by
        gcongr
        · exact distortion_power n
        · exact cap_power n
      _ = _ := by rw [←pow_add]
  have two : (2:ℝ≥0)≤2^a := by
    calc
      _ = (2:ℝ≥0)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by dsimp [a]; omega)
  calc
    _ ≤ (2:ℝ≥0)^a+2^a := add_le_add product two
    _ = 2^(a+1) := by rw [pow_succ]; ring
    _ = _ := by congr 1; dsimp [a]; omega

theorem seed_power : NativeGateCoordinates.seedFactor q≤
    2^(exponent N+(parameters N).block+3+64*branchBits N) := by
  let D := distortion N
  let F := (2+(radial N).eta)*NativeRadialAttenuation.pathFactor (parameters N).half (radial N)+1
  have generous : 200*D*F≤(2:ℝ≥0)^exponent N := by
    exact_mod_cast NativeWideRows.factor_bound N
  have small : 2*D*F≤(2:ℝ≥0)^exponent N :=
    (show 2*D*F≤200*D*F by gcongr; norm_num).trans generous
  calc
    _ = (2*D*F)*(distortion N*(ReferencePivots.cap N:ℝ≥0)+2) := rfl
    _ ≤ (2:ℝ≥0)^exponent N*2^((parameters N).block+3+64*branchBits N) := by
      gcongr
      exact arm_power N
    _ = _ := by rw [←pow_add]; congr 1; omega

theorem gate_power : NativeGateCoordinates.gateFactor q≤2^geometric N := by
  apply max_le (one_le_pow₀ (by norm_num))
  calc
    _ = 3*((2:ℝ≥0)^exponent N)^3*NativeGateCoordinates.seedFactor q := rfl
    _ ≤ 4*((2:ℝ≥0)^exponent N)^3*2^(exponent N+(parameters N).block+3+64*branchBits N) := by
      gcongr
      · norm_num
      · exact seed_power q
    _ = _ := by
      rw [show (4:ℝ≥0)=2^2 by norm_num,←pow_mul,←pow_add,←pow_add]
      congr 1
      unfold geometric
      omega

theorem multiplier_power : ReferenceDetours.multiplier (NativeGateNames.batch q)≤2^(45+10*dictionaryBits q) := by
  let width := CoarseDictionary.width (NativeRadialCompiler.referenceGraph q).selection.pivots.length (NativeGateNames.batch q).count
  calc
    _ = (31496000000000:ℝ≥0)*(width:ℝ≥0)^10 := by unfold ReferenceDetours.multiplier; push_cast; rfl
    _ ≤ (2:ℝ≥0)^45*(2^dictionaryBits q)^10 := by
      gcongr
      · norm_num
      · exact bits_power width
    _ = _ := by rw [←pow_mul,←pow_add]; congr 1; omega

private theorem twice_plus_one {h u : ℝ≥0} (bound : h≤u) (one : 1≤u) : 2*h+1≤4*u := by
  calc
    _ ≤ 2*u+u := add_le_add (mul_le_mul_of_nonneg_left bound zero_le) one
    _ = 3*u := by ring
    _ ≤ _ := by gcongr; norm_num

theorem coarse_arm_power (n : Nat) : 2*(ReferencePivots.cap n:ℝ≥0)+1≤2^(64*branchBits n+2) := by
  calc
    _ ≤ 4*(2:ℝ≥0)^(64*branchBits n) := twice_plus_one (cap_power n) (one_le_pow₀ (by norm_num))
    _ = _ := by rw [pow_add]; norm_num; ring

theorem eta_inverse : ((radial N).eta)⁻¹=256*((parameters N).block:ℝ≥0) := by
  change (1/(256*((2*NativeRadialCompiler.half N:Nat):ℝ≥0)))⁻¹=_
  rw [NativeRadialCompiler.half_block]
  simp

theorem eta_power : ((radial N).eta)⁻¹≤(2:ℝ≥0)^(8+(parameters N).block) := by
  rw [eta_inverse]
  calc
    _ ≤ 256*(2:ℝ≥0)^(parameters N).block := mul_le_mul_of_nonneg_left (block_power N) zero_le
    _ = _ := by rw [pow_add]; norm_num

theorem macro_power : NativeMacroFamilies.spread q≤2^macroHeight q := by
  apply max_le (one_le_pow₀ (by norm_num))
  change (ReferenceDetours.multiplier (NativeGateNames.batch q)*(2*(ReferencePivots.cap N:ℝ≥0)+1))/(radial N).eta≤_
  rw [div_eq_mul_inv]
  calc
    _ ≤ ((2:ℝ≥0)^(45+10*dictionaryBits q)*2^(64*branchBits N+2))*2^(8+(parameters N).block) := by
      gcongr
      · exact multiplier_power q
      · exact coarse_arm_power N
      · exact eta_power q
    _ = _ := by rw [←pow_add,←pow_add]; congr 1; unfold macroHeight; omega

theorem factor_power : NativeGateCatalog.factor q≤2^height q := by
  calc
    _ ≤ (2:ℝ≥0)^geometric N*2^macroHeight q := by
      apply mul_le_mul (gate_power q) (macro_power q) zero_le zero_le
    _ = _ := by rw [←pow_add]; rfl

/-- Exact window allocation height, determined entirely by graph counts
and the fixed integer parameters. -/
theorem height_formula : height q=60+4*exponent N+2*(parameters N).block+128*branchBits N+10*dictionaryBits q := by
  unfold height geometric macroHeight
  omega

theorem catalog_valid (limit : Nat) : NativeGatePriceIndex.ValidInput (height q) (NativeGateCatalog.catalog q limit) := by
  intro i f found
  obtain ⟨pos,order,span⟩ := NativeGateCatalog.catalog_span q limit i f found
  refine ⟨pos,order,?_⟩
  exact span.trans ((mul_le_mul_of_nonneg_right (factor_power q) zero_le).trans_eq (mul_comm ..))

theorem validation (limit : Nat) : NativeGateRangeAssembly.validate (height q) (NativeGateCatalog.catalog q limit)=true :=
  (NativeGateRangeAssembly.validate_iff _ _).mpr (catalog_valid q limit)

theorem prepared (limit : Nat) : ∃ table,NativeGateRangeAssembly.checked (height q) (NativeGateCatalog.catalog q limit)=some table := by
  unfold NativeGateRangeAssembly.checked
  rw [dite_eq_left (validation q limit)]
  exact ⟨_,rfl⟩

end UndirectedSSSP.NativeGateHeight
