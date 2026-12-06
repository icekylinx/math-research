import NativeGraftExteriorGrants
import NativeExteriorBudgetPositive

/-! The honest hard receiver is strictly later than a tight exterior
writer. On strong rows the scaled edge leaves positive slack. An
eligible early donor has a positive envelope, funded by the edge floor. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftExteriorStrict
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeGraftExteriorFees (Donor Mode Moved Z)
open NativeGraftPassivePrices (delta epsilon)
open NativeRoles (Address)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "data" => (T).get
local notation "E" => HardeningPipeline.edges q.numerical

theorem actual (mode : Mode) (op : NativeRoles.Operation E) (fromMode : Donor mode op.tail.role)
    (head : op.head.role=.hard) (mark : (data op.head.site).hard=true) (apart : op.tail.site≠op.head.site)
    (d key : ℝ) (price : NativeGraftExteriorGrants.Allowed q mode op d key)
    (soft : mode≠.hard→(data op.tail.site).hard=false) (hard : mode=.hard→(data op.tail.site).hard=true) :
    key+max (NativeDelays.operation delta (P).guard T op).work (Moved mode (data op.tail.site).radius)<d+((E).get op.id).weight := by
  let x := data op.tail.site
  let y := data op.head.site
  let w := ((E).get op.id).weight
  have outside : NativeDelays.interior x y=false := by simp [NativeDelays.interior,show y.hard=true from mark]
  have zero := NativeDelays.hard_radius_zero G op.head.site mark
  change y.radius=0 at zero
  have beta := NativeDelays.cached_beta_nonneg G op.tail.site
  change 0≤x.envelope.beta at beta
  have pos : 0<(w:ℝ) := by exact_mod_cast (show 0<((E).get op.id).weight by simpa only [HardeningPipeline.edges_get] using NativeGroupedSolve.positive q op.id)
  have a := x.radius.coe_nonneg
  have ub : key≤d+2*(x.radius:ℝ) := by
    rcases price with h|⟨_,_,h⟩
    · change key≤Z mode d x.radius x.envelope.beta at h
      cases mode <;> simp only [Z] at h <;> linarith
    · exact h
  have wh := NativeDelays.hard_contact G op (.inr mark)
  change x.radius+y.radius≤w at wh
  have diff : x.radius≤w := by simpa only [zero,add_zero] using wh
  have asReal : (x.radius:ℝ)≤w := by exact_mod_cast diff
  have coef : (delta:ℝ)=1/786432 := by norm_num [delta]
  change key+max (NativeDelays.row delta (P).guard op.tail.role op.head.role x y w).work (Moved mode x.radius)<d+w
  rw [NativeGraftExteriorFees.price mode (P).guard x y w fromMode (.inr head) outside,coef,ite_eq_left wh]
  split
  · rename_i big
    have short : (4:ℝ≥0)*x.radius≤w := by
      rw [zero,add_zero] at big
      exact (mul_le_mul_of_nonneg_right (by norm_num [NativeRadialCompiler.parameters]) zero_le).trans big
    have real_ : 4*(x.radius:ℝ)≤w := by exact_mod_cast short
    rw [add_max,max_lt_iff]
    cases mode <;> simp only [Moved,epsilon] <;> constructor <;> linarith
  · rename_i notBig
    have eligible : NativeRoles.earlyEligible T (P).guard op.tail.site op.head.site w=true := by
      change (!(decide ((P).guard*(x.radius+y.radius)≤w)) && (decide (x.radius+y.radius≤w) || decide (y.radius<x.radius)))=true
      simp [notBig,wh]
    have initial : key≤Z mode d x.radius x.envelope.beta := price.elim id (fun h => Bool.noConfusion (eligible.symm.trans h.2.1))
    rw [zero,NNReal.coe_zero,sub_zero,add_max,max_lt_iff]
    cases mode with
    | hard =>
      have tiny : x.radius=0 := NativeDelays.hard_radius_zero G op.tail.site (hard rfl)
      simp only [Z,Moved,NativeGraftExteriorFees.rear,NativeGraftExteriorFees.advance,tiny,NNReal.coe_zero,sub_zero,add_zero] at initial ⊢
      constructor <;> linarith
    | high =>
      obtain ⟨j,own⟩ := NativeGraftExteriorGrants.owned q op.tail.site (soft (by intro h;cases h))
      have funded : 0<x.envelope.beta := NativeExteriorBudgetPositive.beta q op apart op.tail.site j own
      simp only [Z,Moved,NativeGraftExteriorFees.rear,NativeGraftExteriorFees.advance,add_zero] at initial ⊢
      constructor <;> linarith
    | low =>
      simp only [Z,Moved,NativeGraftExteriorFees.rear,NativeGraftExteriorFees.advance,epsilon,add_zero] at initial ⊢
      constructor <;> linarith

end UndirectedSSSP.NativeGraftExteriorStrict
