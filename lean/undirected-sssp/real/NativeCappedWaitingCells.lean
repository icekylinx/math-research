import NativeCappedContacts
import NativeClockGaps

/-! Count distinct nominal cell probes on the actual cursor. In a
single invocation each returned frame advances by at least one width.
A boundary offer bounds all such failed probes until its range opens. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedWaitingCells

open NativeLocalCursor (Grid scan cell)
open NativeClockMachine (Frame Parent)
open NativeCuts (Cut Slice)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

theorem separated (g : Grid) (lo : ℝ) (hi : Cut ℝ) (a : ℝ) :
    (∀s∈(scan g lo hi a).cells,a≤s.nominal) ∧
      (scan g lo hi a).cells.Pairwise (fun s t => s.nominal+g.width≤t.nominal) := by
  have here_ : (cell g a lo hi).nominal=a := by simp [cell,NativeSchedule.clipped]
  rw [scan.eq_def];split
  · exact ⟨by simp,by simp⟩
  · split
    · exact ⟨by simp,by simp⟩
    · split
      · have tail := separated g lo hi (a+g.width)
        unfold NativeLocalCursor.prepend;split
        · refine ⟨?_,List.pairwise_cons.mpr ⟨by simpa only [here_] using tail.1,tail.2⟩⟩
          intro s here
          rcases List.mem_cons.mp here with rfl|later
          · exact here_.ge
          · exact (le_add_of_nonneg_right g.positive.le).trans (tail.1 s later)
        · exact ⟨fun s later => (le_add_of_nonneg_right g.positive.le).trans (tail.1 s later),tail.2⟩
      · exact ⟨fun s here => by obtain rfl := List.mem_singleton.mp here;exact here_.ge,by simp⟩
termination_by ArchiveRoot.budget a g.cap g.width g.positive
decreasing_by
  apply ArchiveRoot.advances
  have fit : a+g.width≤g.cap ∧ a+g.width≤hi.endpoint := by assumption
  linarith [g.positive,fit.1]

theorem advance (w : ℝ) (pos : 0<w) (p : Parent tag) (entry : NativeClockMachine.Memo) (tested setup : Nat) :
    (NativeClockMachine.advance w pos p entry tested setup).frames.Pairwise (fun f j => f.nominal+w≤j.nominal) := by
  change ((NativeLocalCursor.resume _ p.lo p.hi entry.next).cells.map _).Pairwise _
  rw [List.pairwise_map]
  cases e : entry.next with
  | none => exact .nil
  | some a => exact (separated ⟨w,pos,entry.cap⟩ p.lo p.hi a).2

theorem enter (w : ℝ) (pos : 0<w) (reserve : ℝ) (p : Parent tag) (memo : Option NativeClockMachine.Memo) (minimum : Unit → Option ℝ) :
    (NativeClockMachine.enter w pos reserve p memo minimum).frames.Pairwise (fun f j => f.nominal+w≤j.nominal) := by
  cases memo with
  | some entry => exact advance _ _ _ _ _ _
  | none =>
    unfold NativeClockMachine.enter
    cases minimum () with
    | none => exact .nil
    | some z =>
      dsimp only
      split
      · exact advance _ _ _ _ _ _
      · exact .nil

theorem count {w : ℝ} (pos : 0<w) (fs : List (Frame w)) (lo hi : ℝ) (fits : lo≤hi)
    (order : fs.Pairwise (fun x y => x.nominal+w≤y.nominal)) (bounds : ∀x∈fs,lo≤x.nominal ∧ x.nominal≤hi) :
    (fs.length:ℝ)*w≤hi-lo+w := by
  induction fs generalizing lo with
  | nil => simp only [List.length_nil,Nat.cast_zero,zero_mul];linarith
  | cons x xs ih =>
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp order
    have first := bounds x List.mem_cons_self
    by_cases empty : xs=[]
    · subst xs;simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one,one_mul];linarith
    · obtain ⟨y,in_⟩ := List.exists_mem_of_ne_nil _ empty
      have later (j) (mem : j∈xs) : x.nominal+w≤j.nominal ∧ j.nominal≤hi := ⟨apart _ mem,(bounds _ (List.mem_cons_of_mem _ mem)).2⟩
      have rest := ih (x.nominal+w) ((later y in_).1.trans (later y in_).2) tail later
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul];linarith [first.1]

theorem subcells (w : ℝ) (pos : 0<w) (reserve : ℝ) (p : Parent tag) (memo : Option NativeClockMachine.Memo)
    (minimum : Unit → Option ℝ) (xs : List (Frame w)) (part : xs.Sublist (NativeClockMachine.enter w pos reserve p memo minimum).frames)
    (lo hi : ℝ) (fits : lo≤hi) (bounds : ∀x∈xs,lo≤x.nominal ∧ x.nominal≤hi) :
    (xs.length:ℝ)*w≤hi-lo+w := count pos xs lo hi fits ((enter w pos reserve p memo minimum).sublist part) bounds

theorem residual {w : ℝ} (born : Frame w) (z span gap : ℝ) (eligible : born.slice.Contains z) (nonneg : 0≤span+gap)
    (xs : List (Frame w)) (ordinal : xs.Pairwise (fun f j => f.nominal+w≤j.nominal))
    (origin : ∀f∈xs,born.nominal≤f.nominal) (waits : ∀f∈xs,f.nominal≤NativeClockGaps.quote born z span gap) :
    (xs.length:ℝ)*w≤span+gap+2*w := by
  let cap := NativeClockGaps.quote born z span gap
  have step : z<born.nominal+w := ((NativeLocalCursor.cell_exact born.active born.nominal born.lo born.hi z).mp eligible).2.1
  have hold : born.nominal≤cap := (le_add_of_nonneg_right born.positive.le).trans (le_max_left ..)
  have price := count born.positive xs born.nominal cap hold ordinal (fun f mem => ⟨origin f mem,waits f mem⟩)
  have above : cap≤born.nominal+w+span+gap := max_le (by linarith) (by linarith)
  linarith

end UndirectedSSSP.NativeCappedWaitingCells
