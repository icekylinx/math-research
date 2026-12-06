import NativeAtomClock
import NativeCertificateTour

/-! Actual local center/stub links carry original-edge routes and their
role phases. The displayed leg quote is the known scaled link price. -/
noncomputable section
namespace UndirectedSSSP.NativeCenterLegs
open scoped NNReal
open NativeLocalCenters (Point Link number decode)
open NativeClockGaps (Anchors Leg Route)
open NativeRoles (Address)
open OriginalOutput (Graph OriginalWalk)
open NativeSelectedPaths (graph)

theorem numbered {V I : Type*} {G : Graph V ℝ≥0 I} {x y : V} {w : ℝ≥0} (path : OriginalWalk G x y w) :
    Nonempty (Route G x y w) := by
  induction path with
  | nil => exact ⟨.point _⟩
  | @snoc u v d w i prior used allowed ih =>
    obtain ⟨priorRoute⟩ := ih
    exact ⟨.join priorRoute (.edge i w used)⟩

theorem padded {A V I : Type*} {G : Graph V ℝ≥0 I} {points : Anchors A V} {x y : A} {price : ℝ≥0}
    (paid : ∃w,OriginalWalk G (points.site x) (points.site y) w ∧
      (w:ℝ)+|points.offset y-points.offset x|≤(price:ℝ)) :
    ∃leg : Leg G points x y,leg.cost=(price:ℝ) := by
  obtain ⟨w,path,bill⟩ := paid
  have low : w≤price := by exact_mod_cast (le_add_of_nonneg_right (abs_nonneg _)).trans bill
  have sub := NNReal.coe_sub low
  have shift : |points.offset y-points.offset x|≤((price-w:ℝ≥0):ℝ) := by rw [sub];linarith
  refine ⟨⟨w,Classical.choice (numbered path),price-w,shift⟩,?_⟩
  change (w:ℝ)+((price-w:ℝ≥0):ℝ)=(price:ℝ)
  rw [sub]
  ring

variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q→Address n} {K : ℝ≥0}

def offset (phase : Fin q→ℝ) : Point q→ℝ := Sum.elim phase phase

def points (g : HardeningPipeline.Geometry es p) (ports : Fin q→Address n) (phase : Fin q→ℝ) :
    Anchors (Fin (q+q)) (Fin n) :=
  ⟨fun i => NativeLocalCenters.site g ports (decode i),fun i => offset phase (decode i)⟩

theorem link (phase : Fin q→ℝ) (C : ℝ≥0) (e : Link g ports K)
    (clock : |offset phase e.head-offset phase e.tail|≤(C:ℝ)*(e.cost:ℝ)) :
    ∃leg : Leg (graph es) (points g ports phase) (number e.tail) (number e.head),
      leg.cost=(((K+C)*e.cost:ℝ≥0):ℝ) := by
  obtain ⟨w,path,physical⟩ := e.physical
  apply padded
  refine ⟨w,?_,?_⟩
  · simpa only [points,NativeLocalCenters.decode_number] using path
  · change (w:ℝ)+|offset phase (decode (number e.head))-offset phase (decode (number e.tail))|≤_
    rw [NativeLocalCenters.decode_number,NativeLocalCenters.decode_number,NNReal.coe_mul,NNReal.coe_add]
    have cost : (w:ℝ)≤(K:ℝ)*(e.cost:ℝ) := by exact_mod_cast physical
    nlinarith only [cost,clock]

end UndirectedSSSP.NativeCenterLegs
