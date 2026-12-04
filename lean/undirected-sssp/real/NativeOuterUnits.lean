import NativeOuterMetric
import NativeScaleDivergence
import NativeFinishRoster
import NativeCopiedBoundary

/-! The clock uses the fixed wide scaling epsilon/32 while original
certificate lengths and actual true distances keep their physical units.
The per-parent force bank charges child spans and consecutive real gaps
at the selected rounded clock unit. -/

noncomputable section
set_option maxHeartbeats 1900000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeOuterUnits
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeScaleRoots (Metric)
open NativeRosterDirectory (Compiled)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeGapRelease (Children)
open NativeClockGaps (Leg Anchors)
open NativeFinishResult (Result)
open OriginalOutput (Graph)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "H" => (NativeRadialCompiler.referenceGraph q).reference.index.size
local notation "P" => H+V+V
local notation "rows" => NativeShadowMerge.records q limit
local notation "T" => NativeRecordLegs.Outer q
local notation "E" => NativeMergeHierarchy.Link P (NativeShadowMerge.Id q) Nat

def scale (ε : ℝ) := ε/32

theorem scale_pos {ε : ℝ} (pos : 0<ε) : 0<scale ε := div_pos pos (by norm_num)

variable (ε : ℝ) (ep : 0<ε) (r : Fin ((NativeRadialCompiler.referenceGraph q).reference.index.size+4*(8*q.addresses.size)+4*(8*q.addresses.size)))
  (t : NativeRecordLegs.Outer q) (read : (NativeIntegerRouting.state (NativeShadowMerge.records q limit)).trees.get r=some t)

def metric (e : E) (seen : e∈t.links) (live : 0<e.height) : Metric :=
  let data := NativeOuterMetric.metric q limit r t read e seen live
  ⟨scale ε*data.height,mul_pos (scale_pos ep) data.positive,data.length⟩

theorem short (e : E) (seen : e∈t.links) (live : 0<e.height) :
    let data := metric q limit ε ep r t read e seen live
    (data.length:ℝ)≤(64/ε)*data.height := by
  let old := NativeOuterMetric.metric q limit r t read e seen live
  have paid : (old.length:ℝ)≤2*old.height := NativeOuterMetric.short q limit r t read e seen live
  change (old.length:ℝ)≤64/ε*(ε/32*old.height)
  have ratio : 64/ε*(ε/32*old.height)=2*old.height := by field_simp;ring
  rwa [ratio]

theorem threshold {old unit fee : ℝ} (ep : 0<ε) (rounded : unit≤scale ε*old)
    (cheap : scale ε*fee<unit) : fee<old :=
  (mul_lt_mul_iff_right₀ (scale_pos ep)).mp (cheap.trans_le rounded)

section
variable {a d : Nat} {X Y : Type*} {graph : Graph X ℝ≥0 Y} {points : Anchors (Fin a) X}
  {within : Fin d→Fin a→Prop} {arc : Fin d→Fin d→Prop} {mass bound : ℝ} {costs : Fin d→ℝ}
theorem reserved (out : Result graph points d within arc mass bound costs) (positive : 0<d) :
    (∑i,out.clock.reserve.get i)=∑j,costs j := by
  let f := NativeFinishRoster.child out
  let bij : Fin (d-1+1)≃Fin d := Equiv.ofBijective f ⟨NativeFinishRoster.injective out,NativeFinishRoster.all out positive⟩
  simp_rw [out.charged]
  exact Equiv.sum_comp bij costs
end

variable (idx : Compiled (NativeShadowMerge.records q limit)) (parent : Member (NativeShadowMerge.records q limit))
  (l rr : NativeRecordLegs.Outer q)
  (e : NativeMergeHierarchy.Link ((NativeRadialCompiler.referenceGraph q).reference.index.size+4*(8*q.addresses.size)+4*(8*q.addresses.size)) (NativeShadowMerge.Id q) Nat)
  (atParent : parent.val.tree=.join l e rr)
local notation "out" => NativeShadowFinish.build q limit idx parent l rr e atParent
local notation "d" => (idx.data.get (address rows parent)).size
local notation "S" => (NativeCatalogTours.localData q limit parent).cert.mass
local notation "cutoff" => ((NativeShadowFinish.price q limit e.height):ℝ)

theorem reserves : (∑i,(out).clock.reserve.get i)≤S := by
  rw [reserved out (NativeRosterFinish.size_positive rows idx parent l rr e atParent)]
  have funds := NativeRosterFinish.budgets rows idx parent l rr e atParent (NativeCatalogTours.localData q limit parent).cert _ (NativeCatalogTours.localData q limit parent).priced
  change (∑i,4*NativeShadowFinish.reserve q limit idx parent l rr e atParent i)≤4*S at funds
  rw [←Finset.mul_sum] at funds
  linarith

theorem bank (unit : ℝ) (up : 0<unit) :
    NativeGapRelease.bank (out).clock unit (Vector.replicate (d-1+1) false)≤14*S+4*(cutoff+unit)*d := by
  have one := NativeGapRelease.initial_budget (out).clock unit up
  have rs := reserves q limit idx parent l rr e atParent
  have after := (out).budget
  have count : d-1+1=d := by have pos := NativeRosterFinish.size_positive rows idx parent l rr e atParent;omega
  have sumConst : (∑_ : Fin (d-1+1),2*unit)=(d:ℝ)*(2*unit) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,count]
  rw [Finset.sum_add_distrib,sumConst] at one
  linarith

include ep in
theorem normalized (unit : ℝ) (up : 0<unit) (rounded : scale ε*cutoff≤2*unit) :
    NativeGapRelease.bank (out).clock unit (Vector.replicate (d-1+1) false)/unit≤
      14*S/unit+(4+8/scale ε)*d := by
  have scalePos := scale_pos ep
  have diff : cutoff≤(2/scale ε)*unit := by
    have convert := (le_div_iff₀ scalePos).mpr (by simpa only [mul_comm] using rounded : cutoff*scale ε≤2*unit)
    calc cutoff≤2*unit/scale ε := convert
         _=(2/scale ε)*unit := by ring
  have paid := bank q limit idx parent l rr e atParent unit up
  apply (div_le_iff₀ up).mpr
  rw [add_mul,div_mul_cancel₀ _ up.ne']
  have cap := mul_le_mul_of_nonneg_right diff (Nat.cast_nonneg (α:=ℝ) d)
  have rhs : (4+8/scale ε)*(d:ℝ)*unit=4*unit*d+4*((2/scale ε)*unit*d) := by ring
  rw [rhs]
  linarith

end UndirectedSSSP.NativeOuterUnits
