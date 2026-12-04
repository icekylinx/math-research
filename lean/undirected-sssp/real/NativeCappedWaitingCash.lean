import NativeCappedGroupWaiting

/-! The single cold range of a freshly opened group is funded by the
group's permanent reserve. Its remaining initial credit is the sum
of actual child radii and gaps. All recorded cash balances stay
nonnegative. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedWaitingCash
open scoped NNReal BigOperators
open NativeClockGaps (Anchors)
open NativeColdPhysical (State)
open NativeColdIntervals (Range)
open NativeColdProgram (Loop)
open NativeGapRelease (Children bank)
open NativeCappedWaitingPotential (total value endpoints unit)
open NativeCappedWaitingLedger (rent)
open OriginalOutput (Graph)
variable {A T V I M : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {zone : Range h}
variable (bands : NativeColdBands.Children zone m) (c : Children G pts m)

def income (w reserve : ℝ) := reserve+2*w+2*(∑i : Fin (m+1), (c.reserve.get i+2*w))+2*(∑i : Fin m,(c.between i).cost)

theorem nonnegative (w : ℝ) (pos : 0<w) (cap at_ : ℝ) (s : Loop A T t h m M) :
    0≤rent bands c w cap at_ s := by
  apply add_nonneg
  · apply List.sum_nonneg
    intro y present
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp present
    cases x with
    | hot => exact le_rfl
    | cold r =>
      simp only [value]
      cases endpoints bands r with
      | none => exact le_rfl
      | some e => exact le_max_left ..
  · apply Finset.sum_nonneg
    intro i _
    split
    · exact le_rfl
    · exact add_nonneg (NativeCappedWaitingBirth.left_nonneg c pos.le i) (NativeCappedWaitingBirth.right_nonneg c pos.le i)

theorem fresh (w : ℝ) (pos : 0<w) (reserve cap at_ z : ℝ) (nn : 0≤reserve) (limit : cap≤z+reserve)
    (near : z≤at_+w) (s : State A T t h) :
    rent (M:=M) bands c w cap at_ ⟨s,Vector.replicate (m+1) false,[.cold zone]⟩≤income c w reserve := by
  let price := fun a => min (s.store.machine.key a) cap
  have single : value (M:=M) bands c price w at_ (.cold zone)≤reserve+2*w := by
    simp only [value]
    cases endpoints bands zone with
    | none => change 0≤reserve+2*w;linarith
    | some e =>
      change max 0 (min (price (c.anchor.get e.1)) (price (c.anchor.get e.2))+w-at_)≤_
      apply max_le (by linarith)
      have bounded : min (price (c.anchor.get e.1)) (price (c.anchor.get e.2))≤cap :=
        (min_le_left ..).trans (min_le_right ..)
      linarith
  have fund := NativeGapRelease.initial_budget c w pos
  unfold rent total income
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  change value (M:=M) bands c price w at_ (.cold zone)+_≤_
  linarith

end UndirectedSSSP.NativeCappedWaitingCash
