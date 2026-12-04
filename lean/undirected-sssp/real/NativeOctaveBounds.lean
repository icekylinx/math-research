import NativeOctaveOffsets

/-! The ideal integer origin indexes fit in the actually allocated common
arrays. These bounds justify each narrowed search along a physical link. -/
noncomputable section
namespace UndirectedSSSP.NativeOctaveBounds
open scoped NNReal
open NativeClassSpans (Input block bottom height roots allowance)
open NativeOctaveOffsets (Fits ideal)
open NativeRadialEnvelope (Directed)
variable {n m : Nat} (q : Input n m)
def index (a : Fin n) := ideal (bottom q (block q a)) (q.base.get a)

theorem fits (positive : ∀x,0<q.base.get x) (a : Fin n) : Fits (bottom q (block q a)) (q.base.get a) (index q a) :=
  NativeOctaveOffsets.ideal_spec (positive ((roots q).get (block q a))) ((NativeClassSpans.minimum q _).2 a rfl)

theorem root {c : NativeClassSpans.Block q} (positive : ∀x,0<q.base.get x) : index q ((roots q).get c)=0 := by
  rw [index,(NativeClassSpans.minimum q c).1]
  exact NativeOctaveOffsets.origin (positive _)

theorem horizon (positive : ∀x,0<q.base.get x) (mirror : ∀{x y},Directed q.edges x y → Directed q.edges y x)
    (step : ∀{x y},Directed q.edges x y → q.base.get y≤q.base.get x*2^allowance q x) (a : Fin n) :
    index q a+q.span.get a≤(height q).get (block q a) := by
  have pos := positive ((roots q).get (block q a))
  have upper := NativeClassSpans.ceiling q mirror step a
  have lower := (NativeOctaveOffsets.translate (fits q positive a) (q.span.get a)).1
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ≥0)<2)).mp ((mul_le_mul_iff_right₀ pos).mp (lower.trans upper))

end UndirectedSSSP.NativeOctaveBounds
