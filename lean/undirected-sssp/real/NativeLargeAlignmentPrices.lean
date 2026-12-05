import NativeLargeParentClock
import Mathlib.Tactic.Linarith

/-! The numerical opening cost only requires the actual parent hit. Count the
subtractions performed by the real rewind, including a nonintegral width ratio. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeAlignmentPrices
open NativeClockMachine (Parent)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

private theorem seek (w : ℝ) (pos : 0<w) (z b : ℝ) :
    let result := NativeWarmFrames.seek w pos z b
    result.1≤z ∧ b=result.1+(result.2:ℝ)*w ∧ (z<b+w → z<result.1+w) := by
  rw [NativeWarmFrames.seek.eq_def]
  split
  next done =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact ⟨done,rfl,id⟩
  next later =>
    have prev := seek w pos z (b-w)
    let result := NativeWarmFrames.seek w pos z (b-w)
    change result.1≤z ∧ b=result.1+((result.2+1:Nat):ℝ)*w ∧ (z<b+w → z<result.1+w)
    have eq : b-w=result.1+(result.2:ℝ)*w := prev.2.1
    have bound : z<result.1+w := prev.2.2 (by linarith [lt_of_not_ge later])
    refine ⟨prev.1,?_,fun _ => bound⟩
    push_cast
    linarith only [eq]
termination_by ArchiveRoot.budget (-b) (-z) w pos
decreasing_by
  have step := ArchiveRoot.advances (-b) (-z) w pos (by linarith)
  rw [show -(b-w) = -b+w by ring]
  exact step

theorem start (w : ℝ) (pos : 0<w) (span : ℝ) (nn : 0≤span) {tag : Option ℝ} (parent : Parent tag)
    (z : ℝ) (hit : parent.lo≤z ∧ parent.hi.Admits z) :
    let first := parent.start w pos z span
    first.1≤z ∧ z<first.1+w ∧ (first.2:ℝ)*w≤span+3*w ∧ z≤parent.cap := by
  cases parent with
  | root lo hi =>
    exact ⟨le_rfl,by linarith,by dsimp [Parent.start];norm_num;linarith,NativeSchedule.accepted_le hit.2⟩
  | @localCell v f =>
    have valid := (NativeLocalCursor.cell_exact f.active f.nominal f.lo f.hi z).mp hit
    have top : z≤f.cap := valid.2.2.2.2
    have bound : z<f.nominal+v := valid.2.1
    unfold Parent.start
    split
    next skip => exact ⟨le_rfl,by linarith,by norm_num;linarith,top⟩
    next close =>
      have limits := seek w pos z (f.nominal+v)
      let out := NativeWarmFrames.seek w pos z (f.nominal+v)
      have budget : f.nominal+v=out.1+(out.2:ℝ)*w := limits.2.1
      have inside : z<out.1+w := limits.2.2 (by linarith)
      refine ⟨limits.1,inside,?_,top⟩
      change ((out.2+2:Nat):ℝ)*w≤span+3*w
      push_cast
      linarith only [inside,budget,le_of_not_gt close]

theorem opening (w : ℝ) (pos : 0<w) (span : ℝ) (nn : 0≤span) {tag : Option ℝ} (parent : Parent tag)
    (z : ℝ) (hit : parent.lo≤z ∧ parent.hi.Admits z) :
    let first := parent.start w pos z span
    let g : NativeLocalCursor.Grid := ⟨w,pos,min (z+span) parent.cap⟩
    (NativeLocalCursor.credit g (some first.1):ℝ)*w≤span+3*w ∧ (first.2:ℝ)*w≤span+3*w := by
  obtain ⟨before,inside,expense,parentCap⟩ := start w pos span nn parent z hit
  let first := parent.start w pos z span
  let g : NativeLocalCursor.Grid := ⟨w,pos,min (z+span) parent.cap⟩
  have enough : first.1≤g.cap := before.trans (le_min (by linarith) parentCap)
  have raw := NativeCursorAlignment.credit_width g enough
  change (NativeLocalCursor.credit g (some first.1):ℝ)*w≤min (z+span) parent.cap-first.1+2*w at raw
  exact ⟨by linarith [min_le_left (z+span) parent.cap],expense⟩

end UndirectedSSSP.NativeLargeAlignmentPrices
