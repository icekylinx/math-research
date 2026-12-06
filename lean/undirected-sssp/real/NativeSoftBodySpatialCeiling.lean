import NativeSoftBodyFusedRoster
import NativeSchedule

/-! A physical reading has antitone LCA cuts along the prepared ticket
order. The first site of an interval therefore tests its entire range
against a lower bound on the prices in that interval. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodySpatialCeiling
open ProxyCalendar.ObservedForest (Cursor)
open NativeSchedule (Reading Positioned)
open NativeSoftBodyFusedRoster (first)
open NativeCuts (Cut)
open MarkTree (Site)
open OrderedCuts (rank)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

theorem cursor {tree : MarkTree.Tree ℝ} (c : Cursor k tree lo hi) (x y : Site tree)
    (order : rank x≤rank y) : (c.cut y).Included (c.cut x) := by
  induction c with
  | leaf => cases x; cases y; exact Cut.inc_refl _
  | left j inside child left right ih =>
    cases x with
    | left a =>
      cases y with
      | left b => exact ih a b order
      | right _ => exact left.inc_trans (child.bounds a).1
    | right a =>
      cases y with
      | left b => have := OrderedCuts.rank_lt b; simp only [rank] at order; omega
      | right _ => exact Cut.inc_refl _
  | right j inside child left right ih =>
    cases x with
    | left a =>
      cases y with
      | left _ => exact Cut.inc_refl _
      | right b => exact (child.bounds b).2.inc_trans right
    | right a =>
      cases y with
      | left b => have := OrderedCuts.rank_lt b; simp only [rank] at order; omega
      | right b => exact ih a b (Nat.le_of_add_le_add_left order)

theorem reading (r : Reading tree) (where_ : Positioned lo hi r) (x y : Site tree)
    (order : rank x≤rank y) : (r.cut y).Included (r.cut x) := by
  obtain ⟨_,_,_,c,_,_,at_,_,_⟩ := where_
  simpa only [at_] using cursor c x y order

@[simp] theorem first_rank (tree : MarkTree.Tree ℝ) : rank (first tree)=0 := by
  induction tree with
  | vertex => rfl
  | join l r w il ir => exact il

theorem interval (r : Reading tree) (where_ : Positioned lo hi r) (x y : Site tree)
    (order : rank x≤rank y) {low price : ℝ} (bound : low≤price)
    (asleep : ¬(r.cut x).Admits low) : ¬(r.cut y).Admits price :=
  fun hit => asleep ((r.cut x).downward bound ((reading r where_ x y order) hit))

theorem whole (r : Reading tree) (where_ : Positioned lo hi r) (y : Site tree)
    {low price : ℝ} (bound : low≤price) (asleep : ¬(r.cut (first tree)).Admits low) :
    ¬(r.cut y).Admits price :=
  interval r where_ _ y (by simp) bound asleep

end UndirectedSSSP.NativeSoftBodySpatialCeiling
