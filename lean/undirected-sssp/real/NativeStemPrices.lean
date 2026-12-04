import NativeRadialCompiler
import ReferenceOwnerDepth

/-! The actual fine arm and coarse owner depth supply all inputs of the
SCC stem inequalities. In particular each private stem uses its own
computed price in the two possible supports of a planning edge. -/

noncomputable section
namespace UndirectedSSSP.NativeStemPrices
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRadialCompiler (parameters radial referenceGraph budgets detours distortion)
open NativeGroupedSolve (geometry positive prepared)
open ReferenceFineScales (prices radii)
open ReferenceRadialNamed (physicalJ)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
local notation "out" => referenceGraph q
local notation "rad" => radial N

theorem coarse_bounds (x : Fin N) :
    let J := physicalJ out (rad).eta (positive q) x
    let b := (radii out).get x
    b ≤ J ∧ J ≤ (ReferencePivots.cap N:ℝ≥0)*b := by
  unfold physicalJ radii
  rw [show (Vector.ofFn _).get x = _ from Vector.getElem_ofFn x.isLt]
  split
  · rename_i hard
    let a := HostReference.address (out).reference.index x hard
    obtain ⟨item,found,low,high,arm⟩ := ReferenceRadialArms.owner_bounds out (rad).eta (positive q) a
    have shorter := (ReferenceOwnerDepth.recovered_bounds out (positive q) found).1.le
    refine ⟨low,high.trans (arm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast shorter) zero_le))⟩
  · simp

theorem bounds (v : Fin N) :
    let plan := budgets q
    let x := NativeShellBudgets.siteInput (NativeRoles.table G) plan.base plan.prices v
    let r := plan.sites.get v
    let D := distortion N
    let F := (2+(rad).eta)*NativeRadialAttenuation.pathFactor (P).half rad+1
    x.base≤r.g ∧ r.g≤x.radius ∧ r.rStar≤r.X ∧ r.X≤3*x.envelope ∧
      r.X≤(D*(ReferencePivots.cap N:ℝ≥0)+2)*r.rStar ∧ x.envelope≤2*D*F*r.X := by
  let arms := prices out (rad).eta (positive q) (P).block (P).blockPositive
  have approx := ReferenceFineScales.approximates out (rad).eta (positive q) (P).block (P).blockPositive
  apply NativeRadialAttenuation.stems_checked (prepared q P) (positive q) (P).blockPositive (P).half
    (P).halfPositive (P).candidate (P).comparable (P).guard (P).envelopeDenominator (P).floor
    (NativeRadialCompiler.guard_constants q) (by norm_num [parameters])
    (by intro z; simp [parameters]; norm_num) rad (by norm_num [radial]) (by norm_num [radial,parameters])
    (by rfl) (detours q) arms (radii out) (physicalJ out (rad).eta (positive q)) (distortion N)
    (ReferencePivots.cap N) (le_add_of_nonneg_left zero_le) approx _ _ v
  · intro x
    have h := coarse_bounds q x
    have d := approx x
    exact ⟨h.1.trans d.1,d.2.trans ((mul_le_mul_of_nonneg_left h.2 zero_le).trans_eq (mul_assoc ..).symm)⟩
  · intro id x y inc cutoff
    exact ReferenceRadialNamed.native_named out (P).guard rfl (positive q) rad id x y _ inc cutoff

theorem coordinate (v : Fin N) :
    let b := budgets q
    let x := NativeShellBudgets.siteInput (NativeRoles.table G) b.base b.prices v
    let r := b.sites.get v
    r.X = x.arm+2*r.g := by
  dsimp only
  have read : (budgets q).sites.get v = NativeShellBudgets.coordinates (distortion N)
      (NativeShellBudgets.siteInput (NativeRoles.table G) (budgets q).base (budgets q).prices v) :=
    Vector.getElem_ofFn v.isLt
  rw [read]
  rfl

theorem phase_budget (v : Fin N) :
    let data := (NativeRoles.table G).get v
    let stem := (((budgets q).sites.get v).g:ℝ)
    16*data.envelope.beta≤stem ∧ data.envelope.b.eval≤stem := by
  let cache := NativeRoles.table G
  have localBounds := NativeShellBudgets.geometry_base_bounds (prepared q P) (positive q) (P).blockPositive
    (P).half (P).halfPositive (P).candidate (P).comparable (P).guard (P).envelopeDenominator (P).floor
    (by intro z; simp [parameters]; norm_num) (by norm_num [parameters]) v (NativeRadialCompiler.guard_constants q)
  have stem := (bounds q v).1
  change (NativeShellBudgets.baseTable cache).get v ≤ ((budgets q).sites.get v).g at stem
  exact ⟨localBounds.1.trans (by exact_mod_cast stem),localBounds.2.1.trans (by exact_mod_cast stem)⟩

end UndirectedSSSP.NativeStemPrices
