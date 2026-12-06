import NativeGeometryFacts

/-! The original edge geometry supplies the endpoint charges used by
protected words. Guarded crossing edges pay in either orientation. -/

noncomputable section

namespace UndirectedSSSP.NativeGeometryWords

open scoped NNReal
open NativeSelectedPaths (graph)
open NativeShortestDependencies (radius)
open NativeGrouping (hardeningInput number)
open OriginalOutput (Incident)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}

variable (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0<(es i).cost)
  (hk : 0<k) (d : Nat) (hd : 0<d) (G A M : ℝ≥0)
  (H₀ : ℝ) (scale : ℝ≥0 → ℝ≥0)

set_option quotPrecheck false
set_option maxHeartbeats 1500000
local notation "geom" => HardeningPipeline.geometry p pos hk d hd G A M scale
local notation "u" => (geom).stage.old.label
local notation "r" => (geom).stage.radii.label
local notation "input" => hardeningInput (HardeningPipeline.edges es) u k d hd G A M H₀
local notation "Q" => HardeningPipeline.marked u (OriginalMarks.selected p)


private theorem pays_old_scale {px py a b w factor : ℝ} (gu : 1≤factor) (up : 0≤px)
    (aa : a≤px) (bb : b≤py) (sum : w<a+b) : w≤4*factor*max px py := by
  let top := max px py
  have nonnegative : 0≤top := up.trans (le_max_left _ _)
  have cap : top≤factor*top := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right gu nonnegative
  have aTop : a≤top := aa.trans (le_max_left _ _)
  have bTop : b≤top := bb.trans (le_max_right _ _)
  have paid : 0≤factor*top := nonnegative.trans cap
  change w≤4*factor*top
  rw [mul_assoc]
  linarith only [sum,aTop,bTop,cap,paid]

private theorem pays_radius {a b : ℝ≥0} {budget H : ℝ} (Hlarge : 1≤H)
    (lower : 64*(a:ℝ)≤budget) (upper : budget≤(b:ℝ)/H) : Geometry.double a≤b := by
  have bound := (le_div_iff₀ (show 0<H by linarith)).mp (lower.trans upper)
  have scaled := mul_le_mul_of_nonneg_left Hlarge (show 0≤64*(a:ℝ) by positivity)
  change (a:ℝ)+(a:ℝ)≤b
  linarith [a.coe_nonneg]

theorem guarded_candidate (parameters : (input).Constants)
    {x y : Fin n} {w : ℝ≥0} (sum : w<r x+r y)
    (tail : (geom).stage.hard.get x=false) (head : (geom).stage.hard.get y=false) :
    RealGroupingGuard.Candidate (input).oldPrice (input).G (number u x) w (number u y) := by
  unfold RealGroupingGuard.Candidate
  rw [NativeGrouping.oldPrice_number,NativeGrouping.oldPrice_number]
  refine ⟨old_pos p pos hk d hd G A M H₀ scale x tail,old_pos p pos hk d hd G A M H₀ scale y head,?_⟩
  have sumR : (w:ℝ)<(r x:ℝ)+r y := sum
  have gu : (1:ℝ)≤G := parameters.oneG
  have xx : (r x:ℝ)≤u x := radius_le_old p pos hk d hd G A M H₀ scale x
  have yy : (r y:ℝ)≤u y := radius_le_old p pos hk d hd G A M H₀ scale y
  exact pays_old_scale gu (u x).coe_nonneg xx yy sumR

private theorem guarded_separation (Hlarge : 1≤H₀)
    (ratio : ∀ w, (scale w : ℝ)=(w : ℝ)/(2*H₀)) (parameters : (input).Constants)
    {x y : Fin n} {w : ℝ≥0} (edge : OriginalMarks.Arc es x w y)
    (sum : w<r x+r y) (tail : (geom).stage.hard.get x=false) (head : (geom).stage.hard.get y=false)
    (order : NativeGrouping.before u x y=true)
    (apart : ∀ j, (geom).owner.get x=some j → (geom).owner.get y≠some j) :
    Geometry.double (r x)≤r y := by
  obtain ⟨j,owner⟩ := owner_of_soft p pos hk d hd G A M H₀ scale x tail
  have off : number u y ∉ (input).body Q (number u x) := by
    intro h
    exact apart j owner ((HardeningPipeline.geometry_body p pos hk d hd G A M H₀ scale x y j owner).mpr h)
  have near := guarded_candidate p pos hk d hd G A M H₀ scale parameters sum tail head
  obtain ⟨first,last⟩ := HardeningPipeline.crossing_budget p pos hk d hd G A M H₀ scale ratio
    x y w edge parameters near tail head order off
  exact pays_radius Hlarge first last

/-- Every original tight incidence and every allowed low hook can appear
in a protected word. In a tight crossing with weight below the radius
sum, the actual guarded grouping supplies the larger endpoint radius. -/
theorem tight_step (Hlarge : 1≤H₀)
    (ratio : ∀ w, (scale w : ℝ)=(w : ℝ)/(2*H₀)) (parameters : (input).Constants)
    (dist : Fin n → ℝ≥0) {x y : Fin n} {i : Fin m} {w : ℝ≥0}
    (edge : Incident (graph es) i x w y) (tight : dist x+w=dist y) :
    NativeProtectedWords.Step geom dist x y w (w+radius geom x+radius geom y) := by
  have positive : 0<w := by
    obtain ⟨row,stored,eq,_⟩ := edge
    have found : (HardeningPipeline.edges es).get i = row := Option.some.inj stored
    rw [← found,HardeningPipeline.edges_get] at eq
    change (es i).cost=w at eq
    exact eq ▸ pos i
  by_cases same : ∃ j, (geom).owner.get x=some j ∧ (geom).owner.get y=some j
  · obtain ⟨j,a,b⟩ := same
    exact .internal edge positive tight a b
  by_cases sum : r x+r y≤w
  · exact NativeProtectedWords.Step.sum_reaching geom dist edge positive tight sum
  have notHard (v : Fin n) (other : Fin n) (ordered : r other≤r v+w)
      (reach : r v+r other≤w → False) : (geom).stage.hard.get v=false := by
    cases hv : (geom).stage.hard.get v with
    | false => rfl
    | true =>
      have cache : ((NativeRoles.table geom).get v).hard=true := by rw [NativeRoles.table_read]; exact hv
      have zero := NativeDelays.hard_radius_zero geom v cache
      rw [NativeRoles.table_read] at zero
      change r v=0 at zero
      exact False.elim (reach (by simpa [zero] using ordered))
  have hx := notHard x y (NativeShortestDependencies.radius_le_of_edge geom edge.reverse) sum
  have hy := notHard y x (NativeShortestDependencies.radius_le_of_edge geom edge) (fun h => sum (by simpa [add_comm] using h))
  have different : x≠y := by
    intro eq
    subst y
    exact (ne_of_gt (lt_add_of_pos_right (dist x) positive)) tight
  have order : NativeGrouping.before u x y=true ∨ NativeGrouping.before u y x=true := by
    rcases lt_trichotomy (u x) (u y) with less | eq | more
    · exact .inl ((NativeGrouping.before_eq_true u x y).mpr (.inl less))
    · rcases lt_or_gt_of_ne different with earlier | later
      · exact .inl ((NativeGrouping.before_eq_true u x y).mpr (.inr ⟨eq,earlier⟩))
      · exact .inr ((NativeGrouping.before_eq_true u y x).mpr (.inr ⟨eq.symm,later⟩))
    · exact .inr ((NativeGrouping.before_eq_true u y x).mpr (.inl more))
  have physical := arc_of_incidence edge
  apply NativeProtectedWords.Step.separated geom dist edge positive tight
  rcases order with early | late
  · exact .inl (guarded_separation p pos hk d hd G A M H₀ scale Hlarge ratio parameters
      physical (lt_of_not_ge sum) hx hy early (fun j a b => same ⟨j,a,b⟩))
  · exact .inr (guarded_separation p pos hk d hd G A M H₀ scale Hlarge ratio parameters
      (OriginalMarks.reverse physical) (by simpa [add_comm] using lt_of_not_ge sum) hy hx late (fun j b a => same ⟨j,a,b⟩))

include H₀ in
theorem geometry_body_limit : NativeProtectedWords.BodyLimit geom (2*d) :=
  fun j => (HardeningPipeline.geometry_body_size p pos hk d hd G A M H₀ scale j).le

end UndirectedSSSP.NativeGeometryWords
