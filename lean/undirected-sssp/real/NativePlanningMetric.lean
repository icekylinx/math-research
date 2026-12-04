import NativeWideRows
import NativeStemPrices

/-! Both outer planning prices pay an original walk between the actual
hard hosts and the phase displacement of their semantic base roles. -/
noncomputable section
namespace UndirectedSSSP.NativePlanningMetric
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry prepared positive)
open NativeRadialCompiler (parameters radial referenceGraph budgets detours distortion)
open NativeWideRows (outerPrice classify)
open NativeRoles (Address Operation)
open NativeDemandWords (Request)
open NativeSelectedPaths (graph)
open OriginalOutput (OriginalWalk)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
local notation "data" => NativeRoles.table G
local notation "out" => referenceGraph q
local notation "rad" => radial N

def sigma (a : Address N) : ℝ :=
  let d := (data).get a.site
  match a.role with
  | .early | .earlyClone => -(16*d.envelope.beta)
  | .late | .lateClone => 16*d.envelope.beta
  | .receipt | .sentinel => -d.envelope.b.eval
  | .entry | .hard => 0

theorem sigma_le (a : Address N) :
    |sigma q a| ≤ (((budgets q).sites.get a.site).g:ℝ) := by
  let x := a.site
  have b := NativeStemPrices.phase_budget q x
  have bp := NativeDelays.cached_beta_nonneg G x
  have sound : 0≤((data).get x).envelope.b.eval := by
    cases h : (G).owner.get x with
    | none => rw [(NativeShellBudgets.base_unowned G x h).2.1]
    | some j =>
      have bounds := NativeShellBudgets.geometry_envelope_bounds (prepared q P) (positive q) (P).blockPositive
        (P).half (P).halfPositive (P).candidate (P).comparable (P).guard (P).envelopeDenominator (P).floor
        (by intro z; simp [parameters]; norm_num) (by norm_num [parameters]) x
        (NativeRadialCompiler.guard_constants q) j h
      exact (mul_nonneg (by norm_num) bp).trans bounds.2.2.2.1
  have hβ : 0≤16*((data).get x).envelope.beta := mul_nonneg (by norm_num) bp
  change |sigma q a| ≤ (((budgets q).sites.get x).g:ℝ)
  unfold sigma
  change |(match a.role with
    | .early | .earlyClone => -(16*((data).get x).envelope.beta)
    | .late | .lateClone => 16*((data).get x).envelope.beta
    | .receipt | .sentinel => -((data).get x).envelope.b.eval
    | .entry | .hard => 0)| ≤ _
  cases a.role <;> simp only [abs_neg,abs_of_nonneg hβ,abs_of_nonneg sound,abs_zero] <;>
    first | exact b.1 | exact b.2 | exact NNReal.coe_nonneg _

def Paid (x y : Address N) (price : ℝ≥0) : Prop :=
  ∃ w, OriginalWalk (graph q.numerical) ((data).get x.site).host ((data).get y.site).host w ∧
    (w:ℝ) + |sigma q x - sigma q y| ≤ price

theorem reverse {x y : Address N} {price : ℝ≥0} (h : Paid q x y price) : Paid q y x price := by
  obtain ⟨w,path,cost⟩ := h
  exact ⟨w,HostReference.reverse_walk path,abs_sub_comm (sigma q x) (sigma q y) ▸ cost⟩

private theorem natural (op : Operation (HardeningPipeline.edges q.numerical)) :
    let e : Request q.numerical := .original 0 op
    let span := NativeRadialEnvelope.distance data op.tail.site op.head.site (NativeRoleWords.weight q.numerical op)
    Paid q e.tail e.head (4*span) := by
  let e : Request q.numerical := .original 0 op
  let x := op.tail.site
  let y := op.head.site
  let w := NativeRoleWords.weight q.numerical op
  let a := (data).get x
  let b := (data).get y
  let span := a.radius+w+b.radius
  have xArm := (NativeRoles.host_sound G x).2
  have yArm := (NativeRoles.host_sound G y).2
  have path : OriginalWalk (graph q.numerical) a.host b.host span :=
    (xArm.snoc op.original trivial).append (HostReference.reverse_walk yArm)
  have hx : |sigma q e.tail| ≤ (a.radius:ℝ) := (sigma_le q e.tail).trans
    (by exact_mod_cast (NativeStemPrices.bounds q x).2.1)
  have hy : |sigma q e.head| ≤ (b.radius:ℝ) := (sigma_le q e.head).trans
    (by exact_mod_cast (NativeStemPrices.bounds q y).2.1)
  refine ⟨span,path,?_⟩
  change (span:ℝ)+|sigma q e.tail-sigma q e.head| ≤ ((4*span:ℝ≥0):ℝ)
  have off := (abs_sub _ _).trans (add_le_add hx hy)
  dsimp [span]
  linarith [w.coe_nonneg,a.radius.coe_nonneg,b.radius.coe_nonneg]

private theorem owners (op : Operation (HardeningPipeline.edges q.numerical))
    (cutoff : (detours q).get op.id ≤ (rad).eta*NativeRadialEnvelope.distance data op.tail.site op.head.site
      (NativeRoleWords.weight q.numerical op)) :
    let e : Request q.numerical := .original 0 op
    let x := ((budgets q).sites.get op.tail.site).X
    let y := ((budgets q).sites.get op.head.site).X
    Paid q e.tail e.head (x+y+(detours q).get op.id) := by
  let e : Request q.numerical := .original 0 op
  let x := op.tail.site
  let y := op.head.site
  let hx := ((data).get x).host
  let hy := ((data).get y).host
  let plan := budgets q
  let ax := plan.prices.arm.get hx
  let ay := plan.prices.arm.get hy
  let fee := (detours q).get op.id
  obtain ⟨a,left,al⟩ := ReferenceRadialPipeline.host_arm out (rad).eta (positive q) x
  obtain ⟨b,right,bl⟩ := ReferenceRadialPipeline.host_arm out (rad).eta (positive q) y
  obtain ⟨d,mid,dl⟩ := ReferenceDetourLedger.native_paid out (P).guard rfl (positive q) rad op.id x y _
    op.original cutoff
  have path := (left.append mid).append (HostReference.reverse_walk right)
  have ap : a≤ax := al.trans (ReferenceFineScales.approximates out (rad).eta (positive q) (P).block (P).blockPositive hx).1
  have bp : b≤ay := bl.trans (ReferenceFineScales.approximates out (rad).eta (positive q) (P).block (P).blockPositive hy).1
  have off := (abs_sub (sigma q e.tail) (sigma q e.head)).trans (add_le_add (sigma_le q e.tail) (sigma_le q e.head))
  refine ⟨a+d+b,path,?_⟩
  let rx := plan.sites.get x
  let ry := plan.sites.get y
  change ((a+d+b:ℝ≥0):ℝ)+|sigma q e.tail-sigma q e.head|≤((rx.X+ry.X+fee:ℝ≥0):ℝ)
  change |sigma q e.tail-sigma q e.head|≤(rx.g:ℝ)+(ry.g:ℝ) at off
  have ex : rx.X = ax+2*rx.g := NativeStemPrices.coordinate q x
  have ey : ry.X = ay+2*ry.g := NativeStemPrices.coordinate q y
  rw [ex,ey]
  push_cast
  have dr : (d:ℝ)≤fee := by exact_mod_cast dl
  linarith [show (a:ℝ)≤ax from ap,show (b:ℝ)≤ay from bp,rx.g.coe_nonneg,ry.g.coe_nonneg]

theorem generated (e : Request q.numerical) (built : e.Generated (P).guard data) :
    Paid q e.tail e.head (outerPrice q 4 e) := by
  cases e with
  | host wake =>
    have mem : wake ∈ NativeRoles.wakes data := built
    have equal := NativeDemandWords.actual_host G mem
    have hard := (NativeRoles.host_sound G wake.guest).1
    have same : ((data).get wake.host).host=((data).get wake.guest).host := by
      rw [equal]; exact NativeRadialEnvelope.hard_host_self G (positive q) _ hard
    let dst : Address N := ⟨wake.guest,.late⟩
    refine ⟨0,same.symm ▸ OriginalOutput.Walk.nil,?_⟩
    have h := (sigma_le q dst).trans (by exact_mod_cast (NativeStemPrices.bounds q wake.guest).2.1)
    change |sigma q dst| ≤ (((data).get wake.guest).radius:ℝ) at h
    change (0:ℝ)+|0-sigma q dst| ≤ ((2*((data).get wake.guest).radius:ℝ≥0):ℝ)
    simp only [zero_add,zero_sub,abs_neg,NNReal.coe_mul,NNReal.coe_ofNat]
    linarith [((data).get wake.guest).radius.coe_nonneg]
  | original ordinal op =>
    let span := NativeRadialEnvelope.distance data op.tail.site op.head.site (NativeRoleWords.weight q.numerical op)
    let fee := (detours q).get op.id
    let stem := ((budgets q).sites.get op.tail.site).X+((budgets q).sites.get op.head.site).X
    have physical := natural q op
    change Paid q _ _ (match (if (rad).eta*span<fee then NativeWideRows.Kind.paidMacro
        else if stem<fee then .stemMacro else .radial) with
      | .paidMacro => 4*span | .stemMacro => 4*fee | .radial => min (4*span) (4*stem+fee))
    by_cases outside : (rad).eta*span < fee
    · rw [ite_eq_left outside]; exact physical
    · rw [ite_eq_right outside]
      obtain ⟨w,path,small⟩ := owners q op (le_of_not_gt outside)
      by_cases large : stem<fee
      · rw [ite_eq_left large]
        refine ⟨w,path,small.trans ?_⟩
        change ((stem+fee:ℝ≥0):ℝ) ≤ ((4*fee:ℝ≥0):ℝ)
        push_cast
        linarith [show (stem:ℝ)<fee from large,fee.coe_nonneg]
      · rw [ite_eq_right large]
        change Paid q _ _ (min (4*span) (4*stem+fee))
        by_cases first : 4*span≤4*stem+fee
        · rw [min_eq_left first]; exact physical
        · rw [min_eq_right (le_of_not_ge first)]
          refine ⟨w,path,small.trans ?_⟩
          change ((stem+fee:ℝ≥0):ℝ) ≤ ((4*stem+fee:ℝ≥0):ℝ)
          push_cast
          linarith [stem.coe_nonneg]

/-- The second macro price is affordable because it also passed the
first radial cutoff. The cap is uniform over all typed occurrences. -/
theorem outer_le (ε : ℝ) (e : Request q.numerical) :
    outerPrice q 4 e ≤ 4*NativeDemandWords.support G ε (P).guard e := by
  cases e with
  | host wake =>
    let r := ((data).get wake.guest).radius
    change 2*r ≤ 4*(r+r)
    rw [←two_mul]
    exact le_mul_of_one_le_left zero_le (by norm_num)
  | original ordinal op =>
    let span := NativeRadialEnvelope.distance data op.tail.site op.head.site (NativeRoleWords.weight q.numerical op)
    let fee := (detours q).get op.id
    let stem := ((budgets q).sites.get op.tail.site).X+((budgets q).sites.get op.head.site).X
    have h : (rad).eta ≤ 1 := by
      change 1/(256*((2*NativeRadialCompiler.half N:Nat):ℝ≥0))≤1
      have t : (1:ℝ≥0) ≤ (2*NativeRadialCompiler.half N:Nat) := by
        exact_mod_cast (show 1≤2*NativeRadialCompiler.half N from
          (NativeRadialCompiler.half_block N).symm ▸ (P).blockPositive)
      exact div_le_one_of_le₀ (t.trans (le_mul_of_one_le_left zero_le (by norm_num))) zero_le
    have natural : NativeDemandWords.support G ε (P).guard (.original ordinal op) = span := by
      unfold NativeDemandWords.support NativeDelays.operation
      exact NativeDelays.row_support _ _ _ _ _ _ _
    rw [natural]
    change (match (if (rad).eta*span<fee then NativeWideRows.Kind.paidMacro
        else if stem<fee then .stemMacro else .radial) with
      | .paidMacro => 4*span | .stemMacro => 4*fee | .radial => min (4*span) (4*stem+fee)) ≤ _
    by_cases outside : (rad).eta*span<fee
    · rw [ite_eq_left outside]
    · rw [ite_eq_right outside]
      by_cases large : stem<fee
      · rw [ite_eq_left large]
        exact mul_le_mul_of_nonneg_left ((le_of_not_gt outside).trans
          (mul_le_of_le_one_left zero_le h)) zero_le
      · rw [ite_eq_right large]
        exact min_le_left _ _

/-- One dyadic rescaling of the planning prices fits the approved old
barrier at every numbered row, including host hooks and both macro kinds. -/
theorem permitted (ε : ℝ) (nonnegative : 0≤ε) (e : Request q.numerical) :
    (ε/32)*(outerPrice q 4 e:ℝ) ≤ e.fee ε (P).guard data := by
  have base := NativeBaseForest.fee G ε nonnegative (P).guard (by norm_num [parameters]) e
  change ε*(NativeDemandWords.support G ε (P).guard e:ℝ)/5 ≤ _ at base
  have natural : (outerPrice q 4 e:ℝ) ≤ 4*(NativeDemandWords.support G ε (P).guard e:ℝ) := by exact_mod_cast outer_le q ε e
  apply le_trans _ base
  calc
    _ ≤ ε/32*(4*(NativeDemandWords.support G ε (P).guard e:ℝ)) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg nonnegative (NativeDemandWords.support G ε (P).guard e).coe_nonneg]

end UndirectedSSSP.NativePlanningMetric
