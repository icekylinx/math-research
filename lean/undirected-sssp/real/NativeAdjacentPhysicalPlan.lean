import NativeAdjacentRetimeMass
import NativeRetimePhysicalPlan

/-! The final callback calendar with adjacent real boundary lengths.
The factor-two physical reserve table computed by the numeric
postorder is safe on this normalized tree. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAdjacentPhysicalPlan
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeClockGaps (Anchors Leg)
open NativePhysicalReserveTable (number subtree embed)
open NativePhysicalRetime (T metricMass original flag)
open NativeRetimeScaleSafety (Fits Static)
open NativeRetimePhysicalPlan (Local)
open NativeAdjacentRetime (metric)
open NativeReserveMetricBounds (names)
open NativeClockBlueprint (size)
open AffordablePlacement (Container)
open MarkTree (Site)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

def Agrees (quote dist : A→A→ℝ≥0) (t : ClockTree) (name : Site t→Option A) :=
  ∀a∈names t name,∀b∈names t name,quote a b=dist a b

theorem split (quote dist : A→A→ℝ≥0) {l r : ClockTree} {w : ℝ} (name : Site (l.join w r)→Option A)
    (agree : Agrees quote dist (l.join w r) name) :
    Agrees quote dist l (name ∘ Site.left) ∧ Agrees quote dist r (name ∘ Site.right) := by
  have all : names (l.join w r) name=names l (name ∘ Site.left)++names r (name ∘ Site.right) := by
    simp only [names,NativeColdLeaves.listed,List.filterMap_append]
  unfold Agrees at agree
  rw [all] at agree
  exact ⟨fun a ha b hb => agree a (List.mem_append_left _ ha) b (List.mem_append_left _ hb),
    fun a ha b hb => agree a (List.mem_append_right _ ha) b (List.mem_append_right _ hb)⟩

theorem fits (reserve : Nat→ℝ) (quote dist : A→A→ℝ≥0) (triangle : ∀a b c,dist a c≤dist a b+dist b c)
    (roads : ∀a b,Leg G pts a b) (eq : ∀a b,(roads a b).cost=(quote a b:ℝ)) (i : Nat) (t : ClockTree)
    (pos : CompleteNativeGrid.PositiveWidths t) (name : Site t→Option A)
    (law : Local reserve roads i t name) (agree : Agrees quote dist t name) :
    Fits reserve i (metric quote t pos name) := by
  induction t generalizing i with
  | vertex => trivial
  | join l w r il ir =>
    let t := l.join w r
    have all := law .here
    have paid := NativeAdjacentRetimeMass.radius quote dist triangle roads eq t pos name agree
    obtain ⟨left,right⟩ := split quote dist name agree
    refine ⟨?_,?_,?_⟩
    · change reserve i=2*((NativePhysicalReserveTree.data roads t name).radius:ℝ) at all
      exact all.le.trans (mul_le_mul_of_nonneg_left paid (by norm_num))
    · apply il _ _ _ _ left
      intro c
      simpa only [number,subtree,embed,Function.comp_def,Nat.add_assoc] using law (.left c)
    · change Fits reserve (i+1+size (original (NativeAdjacentRetime.run quote l _ _).metric)) (metric quote r _ _)
      rw [NativeAdjacentRetime.shape]
      apply ir _ _ _ _ right
      intro c
      simpa only [number,subtree,embed,Function.comp_def,Nat.add_assoc] using law (.right c)

variable (quote dist : A→A→ℝ≥0) (triangle : ∀a b c,dist a c≤dist a b+dist b c)
variable (roads : ∀a b,Leg G pts a b) (eq : ∀a b,(roads a b).cost=(quote a b:ℝ))
variable (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t) (ord : OrderedCuts.Hierarchy t) (name : Site t→Option A)
local notation "newTree" => NativeRetimePayment.tree 2 (by decide) (metric quote t pos name)
local notation "spare" => NativePhysicalReserveTable.spare roads t name
local notation "reserve" => NativePhysicalReserveTable.reserve roads t name
include ord

theorem ordered : NativeScaleMass.Ordered (metric quote t pos name) :=
  NativePhysicalRetime.ordered _ (by rw [metric,NativeAdjacentRetime.shape];exact ord)

theorem payment : NativeRetimePayment.Fits t (newTree) := by
  have h := NativeRetimePayment.aligned (NativeScaleDivergence.raw 2 (by decide) _ (ordered quote t pos ord name))
  rw [metric,NativeAdjacentRetime.shape] at h
  exact h

theorem widths : CompleteNativeGrid.PositiveWidths (newTree) :=
  (NativeScaleClocks.geometry 2 none _ (NativeScaleMass.safe 2 (by decide) _ (ordered quote t pos ord name)) flag).1

include triangle eq in
theorem static_grid (agree : Agrees quote dist t name) : Static (reserve) none 0 (newTree) :=
  NativeRetimeScaleSafety.geom (reserve) 0 _ none (NativeScaleMass.safe 2 (by decide) _ (ordered quote t pos ord name))
    (fits (reserve) quote dist triangle roads eq 0 t pos name (NativeRetimePhysicalPlan.original_reserve roads t name) agree)

include triangle eq in
theorem compiled (agree : Agrees quote dist t name) (h : Nat) (tableNames : Vector (Option A) (2^h)) (fallback : A)
    (tape : OrderedCuts.rank.lpack t≤2^h) :
    let w := widths quote t pos ord name
    let table := NativeCappedPrepared.packets fallback (spare) roads (reserve) tableNames (newTree) w
    ∃code : NativeColdBuild.Prepared G pts h (newTree),NativeColdBuild.build table (reserve) tableNames (newTree) w=some code ∧
      NativeCappedGridResidency.Normal code.depth code.program none := by
  intro w table
  have same := NativeRetimePayment.size (payment quote t pos ord name)
  have ok := NativeCappedPrepared.built fallback (spare) roads (reserve) tableNames (newTree) w (same.le.trans tape)
  obtain ⟨code,atC⟩ := Option.isSome_iff_exists.mp ok
  have ready := NativeRetimeScaleSafety.good (reserve) (NativeColdGeometry.read tableNames) (newTree) w none 0 0
    (static_grid quote dist triangle roads eq t pos ord name agree)
  exact ⟨code,atC,NativeRetimeNormalBuild.build table (reserve) tableNames (newTree) w ready atC⟩

end UndirectedSSSP.NativeAdjacentPhysicalPlan
