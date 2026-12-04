import NativeExteriorCoordinates
import NativeCappedWaitingCursor

/-! A group attached directly to an exterior grid can inherit the
offer's clipping cap without an integral ratio to the exterior width.
Its actual rewind still costs at most its own reserve plus three
widths. The ratio is needed only when propagating a native grid. -/
noncomputable section
namespace UndirectedSSSP.NativeExteriorOpening
open NativeClockMachine (Parent Frame)
open NativeCappedPause (Opening)
open NativeAlignment (OnGrid)
open NativeExteriorCoordinates (phase finish)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

theorem seek (w z b : ℝ) (pos : 0<w) (live : z<b+w) :
    let out := NativeWarmFrames.seek w pos z b
    out.1≤z ∧ z<out.1+w ∧ (out.2:ℝ)*w≤b-z+w := by
  rw [NativeWarmFrames.seek.eq_def]
  split
  next done => exact ⟨done,live,by simp;linarith⟩
  next more =>
    obtain ⟨before,after_,cost⟩ := seek w z (b-w) pos (by linarith)
    exact ⟨before,after_,by push_cast;linarith⟩
termination_by ArchiveRoot.budget (-b) (-z) w pos
decreasing_by
  rw [show -(b-w)= -b+w by ring]
  apply ArchiveRoot.advances
  linarith

theorem initialized (w : ℝ) (pos : 0<w) (z span : ℝ) (nn : 0≤span) (p : Parent tag)
    (fits : p.lo≤z ∧ p.hi.Admits z) :
    let chosen := p.start w pos z span
    let g : NativeLocalCursor.Grid := ⟨w,pos,min (z+span) p.cap⟩
    chosen.1≤z ∧ z<chosen.1+w ∧ (NativeLocalCursor.credit g (some chosen.1):ℝ)*w≤span+3*w ∧ (chosen.2:ℝ)*w≤span+3*w := by
  have before : z≤min (z+span) p.cap := le_min (le_add_of_nonneg_right nn) (NativeCappedPause.below p fits)
  have anchored : (p.start w pos z span).1≤z ∧ z<(p.start w pos z span).1+w ∧ ((p.start w pos z span).2:ℝ)*w≤span+3*w := by
    cases p with
    | root lo hi => simp only [Parent.start,Nat.cast_one,one_mul];exact ⟨le_rfl,by linarith,by linarith⟩
    | @localCell v f =>
      have early : z<f.nominal+v := ((NativeLocalCursor.cell_exact f.active f.nominal f.lo f.hi z).mp fits).2.1
      simp only [Parent.start]
      split
      · simp only [Nat.cast_one,one_mul];exact ⟨le_rfl,by linarith,by linarith⟩
      next bound =>
        obtain ⟨left,right,bill⟩ := seek w z (f.nominal+v) pos (by linarith)
        exact ⟨left,right,by push_cast;linarith⟩
  obtain ⟨left,right,bill⟩ := anchored
  let grid : NativeLocalCursor.Grid := ⟨w,pos,min (z+span) p.cap⟩
  have credit := NativeCursorAlignment.credit_width grid (left.trans before)
  change _*w≤min (z+span) p.cap-(p.start w pos z span).1+2*w at credit
  exact ⟨left,right,by linarith [min_le_left (z+span) p.cap],bill⟩

variable {w : ℝ} {pos : 0<w} {p : Parent tag} {v : NativeClockMachine.Visit w} (o : Opening w pos p v)
include o in
theorem exposed (f : Frame w) (seen : f∈v.frames) :
    f.lo=p.lo ∧ f.hi=p.hi ∧ f.hi.Admits (max f.nominal f.lo) := by
  rw [o.chosen] at seen
  obtain ⟨s,mem,rfl⟩ := List.mem_map.mp seen
  let g : NativeLocalCursor.Grid := ⟨w,pos,o.entry.cap⟩
  obtain ⟨_,_,fit⟩ := (NativeCursorPlan.geometry g p.lo p.hi o.entry.next).1 s mem
  have member := fit.upper fit.inhabited
  have lower : s.lower=max s.nominal p.lo := by
    conv_lhs => rw [fit.actual]
    exact NativeCappedContacts.lower g s.nominal p.lo p.hi
  exact ⟨rfl,rfl,lower ▸ member⟩

theorem anchored (origin q : ℝ) (grid : OnGrid o.entry.origin w o.at_) (f : Frame w) (seen : f∈v.frames) :
    phase w origin q p.lo o.at_≤phase w origin q f.lo f.nominal := by
  have le := (NativeCappedGroupWaiting.entered o f seen).2
  rcases eq_or_lt_of_le le with eq|strict
  · rw [eq,(exposed o f seen).1]
  have grid' : OnGrid o.entry.origin w f.nominal := by
    rw [o.chosen] at seen
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp seen
    change s∈(NativeLocalCursor.resume ⟨w,pos,o.entry.cap⟩ p.lo p.hi o.entry.next).cells at mem
    rw [o.cursor] at mem
    exact (NativeCappedClockRegular.scan_grid ⟨w,pos,o.entry.cap⟩ o.entry.origin p.lo p.hi o.at_ grid).2 s mem
  have sep := NativeExteriorCursor.separated pos grid grid' strict
  have first := (NativeExteriorCoordinates.phase_bounds w origin q p.lo o.at_ pos).2
  have last := (NativeExteriorCoordinates.phase_bounds w origin q f.lo f.nominal pos).1
  linarith

end UndirectedSSSP.NativeExteriorOpening
