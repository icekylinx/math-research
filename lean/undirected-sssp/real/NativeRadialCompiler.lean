import ReferenceFineScales
import NativeGroupedSolve

/-! The positive source quotient supplies the paper block size, coarse
reference forest, radial MST, and dense fine quotient. The shell envelope
uses only computed arm prices. Exact radial distances occur in its proof. -/

noncomputable section
namespace UndirectedSSSP.NativeRadialCompiler
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (prepared geometry positive)
open ReferenceFineScales (prices radii)
open ReferenceRadialPipeline (reference)
open OriginalOutput (IsDistance)
open NativeSelectedPaths (graph)

def half (n : Nat) := 2^(Accounting.T n).log2

def parameters (n : Nat) : NativeGroupedSolve.Parameters where
  block := Accounting.blockSize n
  half := half n
  blockPositive := Nat.pow_pos (by decide)
  halfPositive := Nat.pow_pos (by decide)
  candidate := 4194304
  comparable := 32
  guard := 4194304
  envelopeDenominator := 1048576
  floor q := q/2097152

theorem half_block (n : Nat) : 2*half n = (parameters n).block := by
  change 2*2^(Accounting.T n).log2 = 2^((Accounting.T n).log2+1)
  rw [Nat.pow_succ,Nat.mul_comm]

def radial (n : Nat) : NativeRadialEnvelope.Parameters :=
  ⟨1/(256*(2*(half n):Nat)),(parameters n).guard,32⟩

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable (q : mask.Quotient)

set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "rad" => radial N

def referenceGraph := reference (prepared q P) (positive q)
  (P).blockPositive (P).half (P).halfPositive (P).candidate (P).comparable (P).guard (P).floor (P).guard q.numerical_connected

def detours :=
  ReferenceDetourLedger.detours (ReferenceOwners.compileDetours (referenceGraph q) (positive q))

def distortion (n : Nat) : ℝ≥0 := 3*(parameters n).block+1

def budgets :=
  let out := referenceGraph q
  NativeRadialSCC.compileBudgets (geometry q P) rad (detours q)
    (prices out (rad).eta (positive q) (P).block (P).blockPositive) (radii out) (distortion N)

private theorem guard_constants :
    (NativeGrouping.hardeningInput (HardeningPipeline.edges q.numerical)
      (geometry q P).stage.old.label (P).block (P).half (P).halfPositive
      (P).candidate (P).comparable (P).guard (P).envelopeDenominator).Constants := by
  constructor <;> norm_num [NativeGrouping.hardeningInput,parameters]

private theorem eta_bound (n : Nat) :
    ((radial n).eta:ℝ)*(12*((2*(parameters n).half:Nat):ℝ)) ≤ 3/64 := by
  have h : 0 < ((2 * half n : Nat):ℝ) := by exact_mod_cast Nat.mul_pos (by decide) (parameters n).halfPositive
  change ((1 / (256 * ((2*half n:Nat):ℝ≥0)) : ℝ≥0):ℝ) * (12*((2*half n:Nat):ℝ)) ≤ 3/64
  push_cast
  have hn : (0:ℝ) < half n := by exact_mod_cast (parameters n).halfPositive
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  ring_nf
  linarith

/-- The wide radial no-peak estimate for a physical protected segment,
specialized to the integer parameters and to the computed fine arm,
bottleneck, detour, and SCC tables of the actual source quotient. -/
theorem no_peak (dist : Fin N → ℝ≥0) (metric : ∀ v, IsDistance (graph q.numerical) q.source v (dist v))
    (site : Nat → Fin N) (w c : Nat → ℝ≥0) {last : Nat}
    (rows : ∀ i<last, RadialWidePeak.Step (geometry q P) rad (detours q) dist (site i) (site (i+1)) (w i) (c i)) :
    let F := (2+(rad).eta)*NativeRadialAttenuation.pathFactor (P).half rad+1
    MultiGrid.NoPeak (fun x => ((budgets q).prices.envelope.get (site x):ℝ))
      (200*(distortion N:ℝ)*(F:ℝ)) last := by
  apply ReferenceRadialPipeline.compiled_no_peak (prepared q P) (positive q) (P).blockPositive
    (P).half (P).halfPositive (P).candidate (P).comparable (P).guard (P).envelopeDenominator (P).floor
    (P).guard q.numerical_connected (guard_constants q) (by norm_num [parameters])
    (by intro u; simp [parameters]; norm_num) rad (by norm_num [radial,parameters])
    (by rfl) (by norm_num [radial]) (by norm_num [radial,parameters]) (eta_bound N)
    (distortion N) (le_add_of_nonneg_left zero_le)
    (prices (referenceGraph q) (rad).eta (positive q) (P).block (P).blockPositive)
    (radii (referenceGraph q)) _ dist metric site w c rows
  exact ReferenceFineScales.approximates _ _ _ _ _

end UndirectedSSSP.NativeRadialCompiler
