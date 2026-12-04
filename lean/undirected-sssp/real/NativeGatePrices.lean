import NativePlanningMetric
import ReferenceGateRadii

/-! The original planning supports cover changes of the true extended
bottleneck and both endpoints of either genuine macro family. -/
noncomputable section
namespace UndirectedSSSP.NativeGatePrices
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry positive)
open NativeRadialCompiler (budgets parameters detours radial referenceGraph)
open NativeDemandWords (Request)
open NativeRoles (Operation)
open NativeWideRows (classify outerPrice)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
local notation "data" => NativeRoles.table G
local notation "out" => referenceGraph q
local notation "rad" => radial N

abbrev host (x : Fin N) : ReferenceDetours.Host out := ReferenceRadialNamed.slot out x

theorem host_site (x : Fin N) : HostReference.site (out).reference.index (host q x)=((data).get x).host :=
  ReferenceRadialNamed.slot_site out x

abbrev coarse (x : Fin N) := ReferenceGateRadii.radius out (host q x)
abbrev star (x : Fin N) := ((budgets q).sites.get x).rStar
abbrev stem (x : Fin N) := ((budgets q).sites.get x).g

theorem star_eq (x : Fin N) : star q x=max (coarse q x) (stem q x) := by
  have h := (NativeRoles.host_sound G x).1
  have entry : (budgets q).sites.get x = NativeShellBudgets.coordinates (NativeRadialCompiler.distortion N)
      (NativeShellBudgets.siteInput data (budgets q).base (budgets q).prices x) :=
    Vector.getElem_ofFn x.isLt
  have read : (ReferenceFineScales.radii out).get ((data).get x).host=coarse q x := by
    unfold ReferenceFineScales.radii
    rw [show (Vector.ofFn _).get ((data).get x).host=_ from Vector.getElem_ofFn _]
    exact dite_eq_left h
  unfold star stem
  rw [entry]
  exact congrArg (fun w => max w _) read

abbrev span (op : Operation (HardeningPipeline.edges q.numerical)) :=
  NativeRadialEnvelope.distance data op.tail.site op.head.site (NativeRoleWords.weight q.numerical op)

theorem reference_row (op : Operation (HardeningPipeline.edges q.numerical))
    (different : host q op.tail.site≠host q op.head.site) :
    ∃ i : ReferenceDetours.FullId out,
      let edge := (out).reference.edges.get i
      ((edge.left=host q op.tail.site ∧ edge.right=host q op.head.site) ∨
        (edge.left=host q op.head.site ∧ edge.right=host q op.tail.site)) ∧
      edge.weight=span q op ∧ (ReferenceDetourIndex.price out (positive q)).get i=(detours q).get op.id := by
  apply ReferenceRadialNamed.original_row out (P).guard rfl (positive q) op.id op.original
  intro same
  exact different ((out).reference.index.unique ((host_site q _).trans (same.trans (host_site q _).symm)))

private theorem ref_tag (op : Operation (HardeningPipeline.edges q.numerical)) :
    ReferenceGateRadii.tag out (span q op) (host q op.tail.site) =
      ReferenceGateRadii.tag out (span q op) (host q op.head.site) := by
  by_cases same : host q op.tail.site=host q op.head.site
  · rw [same]
  · obtain ⟨i,ends,price,_⟩ := reference_row q op same
    have exact := ReferenceGateRadii.full out i price.le
    rcases ends with ⟨left,right⟩ | ⟨left,right⟩
    · simpa only [left,right] using exact
    · simpa only [left,right] using exact.symm

private theorem stems_span (op : Operation (HardeningPipeline.edges q.numerical)) :
    stem q op.tail.site≤span q op ∧ stem q op.head.site≤span q op := by
  have lift (x : Fin N) := (NativeStemPrices.bounds q x).2.1
  change _≤((data).get op.tail.site).radius+_+((data).get op.head.site).radius ∧
    _≤((data).get op.tail.site).radius+_+((data).get op.head.site).radius
  exact ⟨(lift _).trans (le_trans (le_add_right le_rfl) (le_add_right le_rfl)),(lift _).trans (le_add_left le_rfl)⟩

private theorem changed_max {u v a b c : ℝ≥0} (x : a≤c) (y : b≤c)
    (different : max u a≠max v b) (coarse : u≠v → u≤c ∧ v≤c) :
    max u a≤c ∧ max v b≤c := by
  by_cases eq : u=v
  · subst v
    have low : u≤c := by
      by_contra! above
      exact different ((max_eq_left (x.trans above.le)).trans (max_eq_left (y.trans above.le)).symm)
    exact ⟨max_le low x,max_le low y⟩
  · obtain ⟨low,high⟩ := coarse eq
    exact ⟨max_le low x,max_le high y⟩

private theorem original_natural (op : Operation (HardeningPipeline.edges q.numerical))
    (diff : star q op.tail.site≠star q op.head.site) :
    star q op.tail.site≤span q op ∧ star q op.head.site≤span q op := by
  rw [star_eq,star_eq] at diff ⊢
  exact changed_max (stems_span q op).1 (stems_span q op).2 diff
    (fun neq => ReferenceGateRadii.changed (ref_tag q op) (.inr neq))

private theorem paid_macro (op : Operation (HardeningPipeline.edges q.numerical))
    (expensive : (rad).eta*span q op < (detours q).get op.id) :
    star q op.tail.site≤span q op ∧ star q op.head.site≤span q op := by
  have differs : ReferenceGateRadii.owner out (host q op.tail.site) ≠ ReferenceGateRadii.owner out (host q op.head.site) := by
    intro eq
    have external := congrArg (HostReference.site (out).reference.index) eq
    change HostReference.site _ (ReferenceDetours.pivotHost _ _)=HostReference.site _ (ReferenceDetours.pivotHost _ _) at external
    rw [ReferenceDetours.pivot_host_site,ReferenceDetours.pivot_host_site] at external
    have idOwner (x : Fin N) : ReferenceDetourLedger.owner out ((data).get x).host =
      (ReferenceDetours.pivotSites out).get (ReferenceOwnerCoverage.arm out (host q x)).owner := by
      exact (congrArg (ReferenceDetourLedger.owner out) (host_site q x).symm).trans (ReferenceDetourLedger.owner_hard out (host q x))
    have zero := ReferenceDetourLedger.same_owner_zero out (P).guard rfl (positive q) op.id op.original
      ((idOwner _).trans (external.trans (idOwner _).symm))
    change (detours q).get op.id=0 at zero
    rw [zero] at expensive
    exact (not_lt_of_ge zero_le) expensive
  have ⟨x,y⟩ := ReferenceGateRadii.changed (ref_tag q op) (.inl differs)
  rw [star_eq,star_eq]
  exact ⟨max_le x (stems_span q op).1,max_le y (stems_span q op).2⟩


/-- Each changed extended bottleneck is paid by the published support.
A genuine macro also pays both bottlenecks when they happen to coincide. -/
theorem endpoints (e : Request q.numerical) (gen : e.Generated (P).guard data)
    (applies : classify q e≠.radial ∨ star q e.tail.site≠star q e.head.site) :
    max (star q e.tail.site) (star q e.head.site)≤outerPrice q 4 e := by
  cases e with
  | host wake =>
    have marked : wake∈NativeRoles.wakes data := gen
    have located := NativeDemandWords.actual_host G marked
    have hard := (NativeRoles.host_sound G wake.guest).1
    have tied : ((data).get wake.host).host=((data).get wake.guest).host := by
      rw [located]; exact NativeRadialEnvelope.hard_host_self G (positive q) _ hard
    have same : host q wake.host=host q wake.guest :=
      (out).reference.index.unique ((host_site q _).trans (tied.trans (host_site q _).symm))
    have diff : star q wake.host≠star q wake.guest := applies.resolve_left (fun bad => bad rfl)
    have hx := (NativeStemPrices.bounds q wake.host).2.1
    change stem q wake.host≤((data).get wake.host).radius at hx
    have z := NativeRadialEnvelope.hard_radius G _ hard
    have sx : stem q wake.host≤((data).get wake.guest).radius :=
      hx.trans (by rw [located,z]; exact zero_le)
    have sy := (NativeStemPrices.bounds q wake.guest).2.1
    rw [star_eq,star_eq] at diff
    have ⟨x,y⟩ := changed_max sx sy diff (fun ne => False.elim (ne (congrArg (ReferenceGateRadii.radius out) same)))
    change max (star q wake.host) (star q wake.guest)≤2*((data).get wake.guest).radius
    rw [star_eq,star_eq]
    exact (max_le x y).trans (by simp [two_mul])
  | original ord op =>
    let x := op.tail.site
    let y := op.head.site
    let charge := (detours q).get op.id
    let arms := ((budgets q).sites.get x).X+((budgets q).sites.get y).X
    have upper : max (star q x) (star q y)≤arms :=
      max_le ((NativeStemPrices.bounds q x).2.2.1.trans (le_add_right le_rfl))
        ((NativeStemPrices.bounds q y).2.2.1.trans (le_add_left le_rfl))
    change max (star q x) (star q y) ≤ (match (if (rad).eta*span q op<charge then NativeWideRows.Kind.paidMacro
      else if arms<charge then .stemMacro else .radial) with
        | .paidMacro => 4*span q op | .stemMacro => 4*charge | .radial => min (4*span q op) (4*arms+charge))
    by_cases expensive : (rad).eta*span q op<charge
    · rw [ite_eq_left expensive]
      obtain ⟨a,b⟩ := paid_macro q op expensive
      exact (max_le a b).trans (le_mul_of_one_le_left zero_le (by norm_num))
    · rw [ite_eq_right expensive]
      by_cases second : arms<charge
      · rw [ite_eq_left second]
        exact (upper.trans second.le).trans (le_mul_of_one_le_left zero_le (by norm_num))
      · rw [ite_eq_right second]
        have kind : classify q (.original ord op)=.radial := by
          change (if (rad).eta*span q op<charge then NativeWideRows.Kind.paidMacro else if arms<charge then .stemMacro else .radial)=_
          rw [ite_eq_right expensive,ite_eq_right second]
        obtain ⟨a,b⟩ := original_natural q op (applies.resolve_left (fun f => f kind))
        exact le_min ((max_le a b).trans (le_mul_of_one_le_left zero_le (by norm_num)))
          (upper.trans ((le_mul_of_one_le_left zero_le (by norm_num : (1:ℝ≥0)≤4)).trans (le_add_right le_rfl)))

end UndirectedSSSP.NativeGatePrices
