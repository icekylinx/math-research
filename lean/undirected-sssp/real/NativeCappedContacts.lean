import NativeCappedLimits

/-! Adjacent *actual* clipped frames meet at the same numerical
boundary, also when an open window contributes no final singleton.
Consequently a child paused at the previous upper endpoint resumes
at the lower endpoint for which its saved state was established. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedContacts

open NativeCuts (Cut Slice)
open NativeClockMachine (Parent Memo Frame)
open NativeLocalCursor (Grid scan resume cell)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

inductive Chain : ℝ → ℝ → List (Slice ℝ) → Prop
  | nil (x : ℝ) : Chain x x []
  | cons (f : Slice ℝ) {z : ℝ} {fs : List (Slice ℝ)} (next : Chain f.rightCut.endpoint z fs) :
      Chain f.lower z (f::fs)

private theorem endpoint (a b : Cut ℝ) : (NativeSchedule.meet a b).endpoint=min a.endpoint b.endpoint := by
  unfold NativeSchedule.meet
  split
  · rename_i low;exact (min_eq_left low.le).symm
  · split
    · rename_i low;exact (min_eq_right low.le).symm
    · rename_i back;exact (min_eq_left (le_of_not_gt back)).symm

theorem lower (g : Grid) (a lo : ℝ) (hi : Cut ℝ) : (cell g a lo hi).lower=max a lo := by
  simp [cell,NativeSchedule.clipped]

theorem upper (g : Grid) (a lo : ℝ) (hi : Cut ℝ) :
    (cell g a lo hi).rightCut.endpoint=min (a+g.width) (min hi.endpoint g.cap) := by
  simp [cell,NativeSchedule.clipped,endpoint,NativeSchedule.lowerCut]

private theorem upper_of_missed {hi : Cut ℝ} {z : ℝ} (miss : ¬hi.Admits z) : hi.endpoint≤z := by
  by_contra! earlier
  cases c : hi.closed <;> simp [Cut.Admits,c,earlier.le,not_le_of_gt earlier] at miss

theorem cells (g : Grid) (a lo : ℝ) (hi : Cut ℝ) (fits : max a lo≤min hi.endpoint g.cap) :
    Chain (max a lo) (min hi.endpoint g.cap) (scan g lo hi a).cells := by
  rw [scan.eq_def]
  have cap := fits.trans (min_le_right ..)
  simp only [not_lt.mpr cap,↓reduceIte]
  split
  · rename_i missed
    have bound := upper_of_missed missed
    have eq := fits.antisymm ((min_le_left ..).trans bound)
    rw [eq]
    exact Chain.nil _
  · split
    · rename_i more
      have nextFit : max (a+g.width) lo≤min hi.endpoint g.cap := max_le (le_min more.2 more.1) ((le_max_right ..).trans fits)
      have tail := cells g (a+g.width) lo hi nextFit
      unfold NativeLocalCursor.prepend
      by_cases keep : max a lo<a+g.width
      · simp only [keep,decide_true,↓reduceIte]
        rw [←lower g a lo hi]
        apply Chain.cons
        rw [upper,min_eq_left (le_min more.2 more.1)]
        rwa [max_eq_left ((le_max_right ..).trans keep.le)] at tail
      · simp only [keep,decide_false,Bool.false_eq_true,↓reduceIte]
        have order : a< a+g.width := lt_add_of_pos_right _ g.positive
        have past : a+g.width≤lo := by
          rcases le_max_iff.mp (le_of_not_gt keep) with back|stop
          · exact (order.not_ge back).elim
          · exact stop
        simpa only [max_eq_right past,max_eq_right (order.le.trans past)] using tail
    · rename_i last
      have beyond : min hi.endpoint g.cap≤a+g.width := le_of_not_ge (by
        intro lt
        exact last ⟨(le_min_iff.mp lt).2,(le_min_iff.mp lt).1⟩)
      rw [←lower g a lo hi]
      apply Chain.cons
      rw [upper,min_eq_right beyond]
      exact Chain.nil _
termination_by ArchiveRoot.budget a g.cap g.width g.positive
decreasing_by
  apply ArchiveRoot.advances
  have fit : a+g.width≤g.cap ∧ a+g.width≤hi.endpoint := by assumption
  linarith [g.positive,fit.1]

theorem advanced (w : ℝ) (pos : 0<w) (p : Parent tag) (m : Memo) (tested setup : Nat) (a : ℝ)
    (at_ : m.next=some a) (fit : max a p.lo≤min p.hi.endpoint m.cap) :
    let run := NativeClockMachine.advance w pos p m tested setup
    Chain (max a p.lo) (min p.hi.endpoint m.cap) (run.frames.map Frame.slice) := by
  let g : Grid := ⟨w,pos,m.cap⟩
  let cells_ := (resume g p.lo p.hi m.next).cells
  have match_ (x : Slice ℝ) (member : x∈cells_) :
      (⟨pos,m.cap,x.nominal,p.lo,p.hi⟩ : Frame w).slice=x := by
    obtain ⟨_,_,test⟩ := (NativeCursorPlan.geometry g p.lo p.hi m.next).1 x member
    exact test.actual.symm
  let f := fun x : Slice ℝ => (⟨pos,m.cap,x.nominal,p.lo,p.hi⟩ : Frame w)
  have same : (cells_.map f).map Frame.slice=cells_ := by
    rw [List.map_map]
    conv_rhs => rw [←List.map_id cells_]
    exact List.map_congr_left match_
  change Chain _ _ ((cells_.map f).map Frame.slice)
  rw [same]
  simpa only [cells_,at_,resume] using cells g a p.lo p.hi fit

end UndirectedSSSP.NativeCappedContacts
