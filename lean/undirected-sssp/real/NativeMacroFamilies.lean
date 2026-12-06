import NativeGateNames
import ReferenceMacroSpread

/-! Genuine macro families have a polynomial support spread at the actual
coarse address. First-class supports use the true request-arm bound; the
second class has exactly one cached numerical price per family. -/
noncomputable section
namespace UndirectedSSSP.NativeMacroFamilies
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRadialCompiler (parameters radial referenceGraph detours)
open NativeGroupedSolve (positive)
open NativeWideRows (classify outerPrice)
open NativeGateNames (family)
open NativeDemandWords (Request)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "rad" => radial N

def amplification : ℝ≥0 := ReferenceDetours.multiplier (NativeGateNames.batch q)*(2*(ReferencePivots.cap N:ℝ≥0)+1)
def spread : ℝ≥0 := max 1 (amplification q/(rad).eta)

theorem eta_positive : 0<(rad).eta := by
  have positive : 0<NativeRadialCompiler.half N := (parameters N).halfPositive
  unfold radial
  dsimp only
  positivity

theorem detour_bound (op : NativeRoles.Operation (HardeningPipeline.edges q.numerical)) :
    (detours q).get op.id≤amplification q*NativeGatePrices.span q op := by
  have estimate := ReferenceMacroSpread.original_bound (referenceGraph q) (parameters N).guard rfl
    (positive q) op.id op.original
  exact estimate.trans_eq (mul_assoc ..).symm

theorem paid_cut (ordinal : Nat) (op : NativeRoles.Operation (HardeningPipeline.edges q.numerical))
    (classified : classify q (.original ordinal op)=.paidMacro) :
    (rad).eta*NativeGatePrices.span q op<(detours q).get op.id := by
  by_contra no
  change ¬ (rad).eta*NativeGatePrices.span q op<(detours q).get op.id at no
  unfold classify at classified
  dsimp only at classified
  rw [ite_eq_right no] at classified
  split at classified <;> contradiction

private theorem separated (a b : NativeGateNames.Address q) (first second : Bool)
    (same : 2*a.val+(if first then 0 else 1)=2*b.val+(if second then 0 else 1)) :
    a=b ∧ first=second := by
  cases first <;> cases second <;> simp only [Bool.false_eq_true,ite_false,ite_true] at same
  all_goals first | omega | exact ⟨Fin.ext (by omega),rfl⟩

theorem same_family {e f : Request q.numerical}
    (left : classify q e≠.radial) (right : classify q f≠.radial) (same : family q e=family q f) :
    ∃ oi oj u v,e=.original oi u ∧ f=.original oj v ∧ classify q e=classify q f ∧
      (detours q).get u.id=(detours q).get v.id := by
  obtain ⟨oi,u,a,rfl,atU,namedU,_⟩ := NativeGateNames.macro_named q e left
  obtain ⟨oj,v,b,rfl,atV,namedV,_⟩ := NativeGateNames.macro_named q f right
  rw [namedU,namedV] at same
  have small (z : NativeWideRows.Kind) :
      (if decide (z=.paidMacro) then 0 else 1)=(if z=.paidMacro then 0 else 1) := by simp
  obtain ⟨equal,kinds⟩ := separated q a b (decide (classify q (.original oi u)=.paidMacro))
    (decide (classify q (.original oj v)=.paidMacro)) (by simpa only [small] using same)
  refine ⟨oi,oj,u,v,rfl,rfl,?_,NativeGateNames.same_detour q atU (equal ▸ atV)⟩
  cases lu : classify q (.original oi u) <;> cases rv : classify q (.original oj v) <;>
    simp_all

theorem first_spread (oi oj : Nat) (u v : NativeRoles.Operation (HardeningPipeline.edges q.numerical))
    (left : classify q (.original oi u)=.paidMacro) (right : classify q (.original oj v)=.paidMacro)
    (same : (detours q).get u.id=(detours q).get v.id) :
    outerPrice q 4 (.original oi u)≤spread q*outerPrice q 4 (.original oj v) := by
  have cut := (paid_cut q oi u left).le
  rw [same] at cut
  have ratio : NativeGatePrices.span q u≤amplification q/(rad).eta*NativeGatePrices.span q v := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (eta_positive q)).mpr
    exact (mul_comm _ _).le.trans (cut.trans (detour_bound q v))
  have scaled := mul_le_mul_of_nonneg_left ratio (by norm_num : (0:ℝ≥0)≤4)
  have larger : amplification q/(rad).eta≤spread q := le_max_right _ _
  calc
    _ = 4*NativeGatePrices.span q u := by simp only [outerPrice,left]
    _ ≤ 4*(amplification q/(rad).eta*NativeGatePrices.span q v) := scaled
    _ = (amplification q/(rad).eta)*(4*NativeGatePrices.span q v) := by ring
    _ ≤ spread q*(4*NativeGatePrices.span q v) := mul_le_mul_of_nonneg_right larger zero_le
    _ = _ := by simp only [outerPrice,right]

/-- The same actual source family uniformly bounds every pair of its
supports. No sorting of its original rows is needed for this guarantee. -/
theorem support_spread {e f : Request q.numerical}
    (left : classify q e≠.radial) (right : classify q f≠.radial) (same : family q e=family q f) :
    outerPrice q 4 e≤spread q*outerPrice q 4 f := by
  obtain ⟨oi,oj,u,v,rfl,rfl,classes,prices⟩ := same_family q left right same
  cases kind : classify q (.original oi u) with
  | radial => exact (left kind).elim
  | paidMacro => exact first_spread q oi oj u v kind (classes.symm.trans kind) prices
  | stemMacro =>
    have other := classes.symm.trans kind
    simp only [outerPrice,kind,other,prices]
    exact le_mul_of_one_le_left zero_le (le_max_left _ _)

end UndirectedSSSP.NativeMacroFamilies
