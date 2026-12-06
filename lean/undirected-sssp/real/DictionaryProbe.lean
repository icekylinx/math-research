import BandWindows

/-! Normalize the matching-batch test by its own partition factor. Only
the band bottom, common level and one global integer cutoff enter the
actual comparison with the incoming request. -/
namespace UndirectedSSSP.DictionaryProbe
open scoped NNReal
open Finset
open OriginalSSSP (Edges)
open OriginalOutput (OriginalWalk)
variable {n m : Nat}

noncomputable def rows (es : Edges n m) (ids : List (Fin m)) (B : SupportNames.Band) (top : Nat) :=
  TrimmedMetric.trimmed (SparseBands.quotient es ids B.threshold) (BandOracle.step B.bottom top)

noncomputable def factor (es : Edges n m) (ids : List (Fin m)) (B : SupportNames.Band) (top : Nat) : ℝ≥0 :=
  BandOracle.factor (TrimmedMetric.compress (rows es ids B top)) top

noncomputable def common (es : Edges n m) (ids : List (Fin m)) (B : SupportNames.Band) (top : Nat) (e : Fin m) : Nat :=
  let q := SparseBands.qmap es B.threshold
  let G := rows es ids B top
  if hs : q (es.get e).left∈TrimmedMetric.sites G then
    if ht : q (es.get e).right∈TrimmedMetric.sites G then
      let s := TrimmedMetric.number G _ hs
      let v := TrimmedMetric.number G _ ht
      DistanceEstimate.common (BandOracle.shared (TrimmedMetric.compress G) B.bottom top s v) (top+1)
    else 0
  else 0

noncomputable def radius (es : Edges n m) (ids : List (Fin m)) (B : SupportNames.Band) (top : Nat) (e : Fin m) :=
  BandOracle.step B.bottom (common es ids B top e)

noncomputable def value (es : Edges n m) (ids : List (Fin m)) (B : SupportNames.Band) (top : Nat) (e : Fin m) :=
  2*factor es ids B top*radius es ids B top e

theorem actual (es : Edges n m) (ids : List (Fin m)) (keeps : (PermanentBands.handles es).toFinset⊆ids.toFinset)
    {B : SupportNames.Band} {top : Nat} {i : Fin m}
    (g : SupportNames.Geometry es (PermanentBands.handles es).toFinset B top i) :
    ∃ w, OriginalWalk (PhysicalSpanner.mask es ids.toFinset) (es.get i).left (es.get i).right w ∧
      w≤value es ids B top i ∧ (∀ z, OriginalWalk (PhysicalSpanner.mask es ids.toFinset) (es.get i).left (es.get i).right z →
      value es ids B top i≤4*factor es ids B top*z) ∧ common es ids B top i≤top := by
  let G := rows es ids B top
  let q := SparseBands.qmap es B.threshold
  obtain ⟨c,d,fc,fd,lo,contract,lift,cap⟩ := SparseBands.distances es ids keeps g
  have trimmed := TrimmedMetric.preserves _ fc cap
  obtain ⟨hs,ht⟩ := TrimmedMetric.positive_ends G trimmed (g.positive.trans_le lo)
  let s := TrimmedMetric.number G _ hs
  let v := TrimmedMetric.number G _ ht
  let compressed := TrimmedMetric.compress G
  have label := TrimmedMetric.compact_label G hs ht trimmed
  have eq : value es ids B top i=BandOracle.estimate compressed B.bottom top s v := by
    simp [value,radius,common,factor,G,q,hs,ht,s,v,compressed,BandOracle.estimate] at *
  obtain ⟨low,high⟩ := BandOracle.estimate_spec compressed B.bottom top s v g.positive label lo contract lift cap
  refine ⟨d,(SupportNames.packed_walks es ids _ _ _).mp (OriginalSSSP.exact_label fd).1,eq ▸ low,?_,?_⟩
  · intro z walk
    have least := (OriginalSSSP.exact_label fd).2 _ ((SupportNames.packed_walks es ids _ _ _).mpr walk)
    rw [eq]
    exact high.trans (mul_le_mul_of_nonneg_left least zero_le)
  · have same := BandOracle.padding compressed B.bottom top s v label (j := top) le_rfl cap
    have limit := DistanceEstimate.ceiling (BandOracle.shared compressed B.bottom top s v) (top+1) top
      (fun j a b => by
        rw [show j=top by omega]
        exact same)
    simpa [common,hs,ht,G,q,s,v,compressed] using limit

/-- Indices address nonnegative powers of the band bottom. When the
difference is negative, the request already exceeds the threshold. -/
noncomputable def fails (a w : ℝ≥0) (j h : Nat) : Bool :=
  if h≤j then decide (w < BandOracle.step a (j-h)) else false

theorem fails_iff {a w : ℝ≥0} (low : a≤w) (j h : Nat) :
    fails a w j h=true ↔ (2:ℝ≥0)^h*w<BandOracle.step a j := by
  have pos : 0<(2:ℝ≥0)^h := by positivity
  by_cases order : h≤j
  · simp only [fails,ite_eq_left order,BandOracle.step]
    have eq : a*2^j = (2:ℝ≥0)^h*(a*2^(j-h)) := by
      conv_lhs => rw [show j=h+(j-h) by omega,pow_add]
      ring
    rw [eq]
    constructor
    · intro comparison
      exact (mul_lt_mul_iff_of_pos_left pos).2 (of_decide_eq_true comparison)
    · intro comparison
      exact decide_eq_true ((mul_lt_mul_iff_of_pos_left pos).1 comparison)
  · have step : (2:ℝ≥0)^j≤2^h := pow_le_pow_right₀ (by norm_num) (by omega)
    have upper : BandOracle.step a j≤2^h*w := by
      simpa [BandOracle.step,mul_comm] using mul_le_mul' step low
    simp [fails,order,not_lt_of_ge upper]

theorem small_route {B delta w K : ℝ≥0} (pos : 0<B) (estimate : 2*B*delta≤4*B*w)
    (cheap : 2*w≤K) : delta≤K := by
  have scale : 0<2*B := mul_pos (by norm_num) pos
  apply (le_of_mul_le_mul_left _ scale)
  calc
    2*B*delta ≤ 4*B*w := estimate
    _ = (2*B)*(2*w) := by ring
    _ ≤ (2*B)*K := mul_le_mul_of_nonneg_left cheap scale.le

end UndirectedSSSP.DictionaryProbe
