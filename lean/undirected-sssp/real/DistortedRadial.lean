import RadialPaths

/-! Distorted protected words in the two-log local primitive.
All comparisons are against actual routes in the numbered graph instance,
and the scale requirement isolates the dependence on the permitted distortion. -/
namespace UndirectedSSSP.DistortedRadial
open PathBound Bottleneck RadialPaths
variable {V : Type*} {edge : V → ℝ → V → Prop}

/-- Concatenation preserves the literal sum of original edge lengths. -/
theorem append {x y z : V} {a b : ℝ} (p : Weighted edge x y a)
    (q : Weighted edge y z b) : Weighted edge x z (a+b) := by
  induction p with
  | nil => simpa using q
  | cons e _ ih => simpa only [add_assoc] using Weighted.cons e (ih q)

theorem no_peak {g : Geometry edge} {x y total peak}
    (p : Word g x y total peak) {C k : ℝ} (cpos : 0 ≤ C)
    (optimal : ∀ a, Weighted edge x y a → total ≤ C*a)
    (scale : 4*C*((g.vertices.length-1 : Nat) : ℝ) ≤ g.scale)
    (wide : 8*C*g.armFactor ≤ k) (one : 1 ≤ k) :
    peak ≤ k*max (g.radius x) (g.radius y) := by
  obtain ⟨_,pn,_,peakLe⟩ := peak_bounds p
  obtain ⟨a,pa,ha⟩ := g.armOut x
  obtain ⟨b,pb,hb⟩ := g.armIn y
  obtain ⟨t,pt,ht⟩ := short_route (div_nonneg pn g.positiveScale.le)
    g.vertices g.complete (owner_path p)
  have cheap := optimal _ (append (append pa pt) pb)
  let mx := max (g.radius x) (g.radius y)
  have xt : g.radius x ≤ mx := le_max_left _ _
  have yt : g.radius y ≤ mx := le_max_right _ _
  have mp : 0 ≤ mx := (g.nonnegative x).trans xt
  have ca := mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left xt g.positiveFactor)) cpos
  have cb := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left yt g.positiveFactor)) cpos
  have bridge := mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*C by positivity)
  have pay := mul_le_mul_of_nonneg_right scale (div_nonneg pn g.positiveScale.le)
  have cancel : g.scale*(peak/g.scale)=peak := by
    rw [mul_comm,div_mul_cancel₀ peak g.positiveScale.ne']
  rw [cancel] at pay
  have bt : 4*C*t ≤ peak := by
    simpa only [mul_assoc] using bridge.trans (by simpa only [mul_assoc] using pay)
  have limit := mul_le_mul_of_nonneg_right wide mp
  have simple : mx ≤ k*mx := by simpa using mul_le_mul_of_nonneg_right one mp
  rcases le_max_iff.mp peakLe with a | b
  · exact a.trans (xt.trans simple)
  · change peak ≤ k*mx
    rw [mul_add,mul_add] at cheap
    simp only [mul_assoc] at limit
    linarith only [cheap,b,ca,cb,bt,limit,pn,show 8*C*(g.armFactor*mx)=8*(C*(g.armFactor*mx)) by ring,
      show 4*C*t=4*(C*t) by ring]

/-- The hypothesis is pointwise over every actual endpoint route of every
contiguous segment. It exactly includes the zero-step and repeated-endpoint
cases. The conclusion simultaneously controls all three-point tests. -/
theorem all_subwords {g : Geometry edge} (v : Nat → V) (w : Nat → ℝ) {N : Nat}
    (rad : ∀ i < N, Radial g (v i) (w i) (v (i+1))) {C k : ℝ} (cpos : 0 ≤ C)
    (optimal : ∀ s l, s+l ≤ N → ∀ a, Weighted edge (v s) (v (s+l)) a → total w s l ≤ C*a)
    (scale : 4*C*((g.vertices.length-1 : Nat) : ℝ) ≤ g.scale)
    (wide : 8*C*g.armFactor ≤ k) (one : 1 ≤ k) :
    MultiGrid.NoPeak (g.radius ∘ v) k N := by
  intro i j l ij jl bound
  have eq : i+(l-i)=l := by omega
  have within : i+(l-i)≤N := by omega
  have h := no_peak (segment v w rad i (l-i) within) cpos (optimal _ _ within) scale wide one
  have inn := inside_peak (g.radius ∘ v) w i (l-i) j ij (by omega)
  simpa only [eq, Function.comp_apply] using inn.trans h

end UndirectedSSSP.DistortedRadial
