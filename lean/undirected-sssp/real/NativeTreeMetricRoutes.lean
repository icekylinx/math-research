import NativeCertificateMetricCache
import NativeCertificateCopyGaps

/-! Compare each shared tree quote with any actual route in the same
numbered tree graph. This converts a certificate traversal budget to
the costs of cached LCA queries, including repeated copy endpoints. -/

noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeTreeMetricRoutes
open scoped NNReal
open OriginalSSSP (Edges)
open MSTTreeBuilder (Named Good)
open NativeClockGaps (Anchors Leg Route)
open NativeCertificateGaps (Gap)
open NativeTreeMetricIndex (distance query)
variable {n m : Nat} (es : Edges n m) {ids : List (Fin m)} {t : Named n m}
    (good : Good (OriginalLocal.tagged es) ids t) (all : ∀i : Fin m,i∈t.ids)

include good all in
theorem row {x y : Fin n} {weight : ℝ≥0} {i : Fin m}
    (used : OriginalOutput.Incident (OriginalSSSP.Graph es) i x weight y) : distance es t x y≤weight := by
  obtain ⟨record,read,priced,ends⟩ := used
  obtain rfl := Option.some.inj read
  have edge : LocalArms.Uses es x i y := ⟨es.get i,rfl,rfl,ends⟩
  exact (NativeTreeMetricIndex.row es good i (all i) edge).trans_eq priced

include good all in
theorem route {x y : Fin n} {weight : ℝ≥0} (path : Route (OriginalSSSP.Graph es) x y weight) :
    distance es t x y≤weight := by
  induction path with
  | point x => rw [NativeTreeMetricIndex.self]
  | edge i price incidence => exact row es good all incidence
  | @join x y z first second left right il ir =>
    exact (NativeTreeMetricIndex.triangle es t x y z).trans (add_le_add il ir)
  | @back x y price out ih =>
    rw [NativeTreeMetricIndex.symmetric]
    exact ih

include good all in
theorem quoted {x y : Fin n} {weight : ℝ≥0} (left : x∈t.sites) (right : y∈t.sites)
    (path : Route (OriginalSSSP.Graph es) x y weight) : query es t x y≤weight := by
  rw [NativeTreeMetricIndex.exact es good x y left right]
  exact route es good all path

variable {A : Type*} {points : Anchors A (Fin n)}

include good all in
theorem leg {a b : A} (left : points.site a∈t.sites) (right : points.site b∈t.sites)
    (path : Leg (OriginalSSSP.Graph es) points a b) :
    (query es t (points.site a) (points.site b):ℝ)≤path.cost := by
  have paid : (query es t (points.site a) (points.site b):ℝ)≤(path.horizontal:ℝ) := by
    exact_mod_cast quoted es good all left right path.path
  exact paid.trans (le_add_of_nonneg_right path.vertical.coe_nonneg)

def total (xs : List (Gap (OriginalSSSP.Graph es) points)) : ℝ :=
  let cached := query es t
  (xs.map (fun edge => (cached (points.site edge.tail) (points.site edge.head):ℝ))).sum

include good all in
theorem gaps (complete : t.sites=Finset.univ) (xs : List (Gap (OriginalSSSP.Graph es) points)) :
    total es (t:=t) xs≤(xs.map (fun edge => edge.leg.cost)).sum := by
  have inTree (a : A) : points.site a∈t.sites := complete ▸ Finset.mem_univ _
  unfold total
  dsimp only
  induction xs with
  | nil => exact le_rfl
  | cons edge rest ih =>
    exact add_le_add (leg es good all (inTree edge.tail) (inTree edge.head) edge.leg) ih

end UndirectedSSSP.NativeTreeMetricRoutes
