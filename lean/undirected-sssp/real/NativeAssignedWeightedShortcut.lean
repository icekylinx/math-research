import NativeAssignedBridgeEdges
import NativePacketSpanBounds

/-! Deleting auxiliary real anchors in increasing DFS order can only
decrease the sum of gap prices divided by their actual LCA units. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedWeightedShortcut
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeVirtualRosters (lca)
open BarrierOrder (HeightOrdered unit)
open CompleteNativeGrid (PositiveWidths)
open MarkTree (Site)
open OrderedCuts (rank)
open NativeReserveMetricBounds (span names)

private theorem capped {t : ClockTree} (h : HeightOrdered t) (x y : Site t) : (lca x y).height≤unit t := by
  induction t with
  | vertex => cases x;cases y;exact le_rfl
  | join l w r il ir =>
    cases x with
    | left x => cases y with
      | left y => exact (il h.2.2.1 x y).trans h.1
      | right => exact le_rfl
    | right x => cases y with
      | left => exact le_rfl
      | right y => exact (ir h.2.2.2 x y).trans h.2.1

theorem positive {t : ClockTree} (pos : PositiveWidths t) (x y : Site t) (before : rank x<rank y) : 0<(lca x y).height := by
  induction t with
  | vertex => cases x;cases y;exact (lt_irrefl _ before).elim
  | join l w r il ir =>
    cases x with
    | left x => cases y with
      | left y => exact il pos.2.1 x y before
      | right => exact pos.1
    | right x => cases y with
      | left => exact pos.1
      | right y => exact ir pos.2.2 x y (Nat.lt_of_add_lt_add_left before)

private theorem forward {l r : ClockTree} (w : ℝ) (x : Site r) (y : Site l) :
    ¬rank (.right (l:=l) (w:=w) x)<rank (.left (r:=r) (w:=w) y) := by
  change ¬rank.lpack l+rank x<rank y
  have lt := OrderedCuts.rank_lt y
  omega

theorem units {t : ClockTree} (shape : HeightOrdered t) (x y z : Site t) (one : rank x<rank y) (two : rank y<rank z) :
    (lca x y).height≤(lca x z).height ∧ (lca y z).height≤(lca x z).height := by
  induction t with
  | vertex => cases x;cases y;exact (lt_irrefl _ one).elim
  | join l w r il ir =>
    cases x with
    | left x => cases y with
      | left y => cases z with
        | left z => exact il shape.2.2.1 x y z one two
        | right z => exact ⟨(capped shape.2.2.1 x y).trans shape.1,le_rfl⟩
      | right y => cases z with
        | left z => exact (forward w y z two).elim
        | right z => exact ⟨le_rfl,(capped shape.2.2.2 y z).trans shape.2.1⟩
    | right x => cases y with
      | left y => exact (forward w x y one).elim
      | right y => cases z with
        | left z => exact (forward w y z two).elim
        | right z => exact ir shape.2.2.2 x y z (Nat.lt_of_add_lt_add_left one) (Nat.lt_of_add_lt_add_left two)

private theorem sublist {A : Type} {R : A→A→Prop} (fare : A→A→ℝ≥0)
    (triangle : ∀a b c,R a b→R b c→fare a c≤fare a b+fare b c) {xs ys : List A}
    (sub : xs.Sublist ys) (order : ys.Pairwise R) :
    span fare xs≤span fare ys ∧ ∀a,(a::ys).Pairwise R→span fare (a::xs)≤span fare (a::ys) := by
  induction sub with
  | slnil => exact ⟨le_rfl,fun _ _ => le_rfl⟩
  | @cons xs ys b h ih =>
    have both := ih (List.pairwise_cons.mp order).2
    refine ⟨both.1.trans ?_,?_⟩
    · cases ys with
      | nil => exact le_rfl
      | cons y ys => exact le_add_of_nonneg_left bot_le
    · intro a sorted
      have left := both.2 a (sorted.sublist ((List.sublist_cons_self b ys).cons_cons a))
      apply left.trans
      cases ys with
      | nil => exact zero_le
      | cons c cs =>
        change fare a c+span fare (c::cs) ≤ fare a b+(fare b c+span fare (c::cs))
        rw [←add_assoc]
        exact add_le_add_left (triangle a b c ((List.pairwise_cons.mp sorted).1 b List.mem_cons_self)
          ((List.pairwise_cons.mp order).1 c List.mem_cons_self)) _
  | @cons_cons xs ys b h ih =>
    have left := (ih (List.pairwise_cons.mp order).2).2 b order
    exact ⟨left,fun a _ => add_le_add_right left (fare a b)⟩

def normalized {A : Type} {t : ClockTree} (metric : A→A→ℝ≥0) (x y : Site t×A) : ℝ≥0 :=
  metric x.2 y.2/(lca x.1 y.1).height.toNNReal

theorem ordered {A : Type} {t : ClockTree} (metric : A→A→ℝ≥0)
    (triangle : ∀a b c,metric a c≤metric a b+metric b c) (shape : HeightOrdered t) (pos : PositiveWidths t)
    {xs ys : List (Site t×A)} (kept : xs.Sublist ys) (order : ys.Pairwise (fun a b => rank a.1<rank b.1)) :
    span (normalized metric) xs≤span (normalized metric) ys := by
  apply (sublist (R:=fun a b : Site t×A => rank a.1<rank b.1) (normalized metric) _ kept order).1
  intro a b c one two
  have bounds := units shape a.1 b.1 c.1 one two
  have lower := positive pos a.1 b.1 one
  have upper := positive pos b.1 c.1 two
  change metric a.2 c.2/(lca a.1 c.1).height.toNNReal≤_+_
  calc
    _ ≤ (metric a.2 b.2+metric b.2 c.2)/(lca a.1 c.1).height.toNNReal := div_le_div_of_nonneg_right (triangle ..) bot_le
    _ = _ := add_div ..
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_left bot_le (Real.toNNReal_pos.mpr lower) (Real.toNNReal_mono bounds.1))
      (div_le_div_of_nonneg_left bot_le (Real.toNNReal_pos.mpr upper) (Real.toNNReal_mono bounds.2))

end UndirectedSSSP.NativeAssignedWeightedShortcut
