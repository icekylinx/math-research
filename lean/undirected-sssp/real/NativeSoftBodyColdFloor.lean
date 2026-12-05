import NativeSoftBodyGridInterval
import NativeSoftBodyWarmOpenings

/-! The first accepted price is within one width of the saved origin.
Consequently every strictly later point of that grid clears the floor
inherited by the initial physical header. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyColdFloor
open NativeClockMachine (Parent Visit enter)
open NativeAlignment (OnGrid)
open NativeSoftBodyWarmOpenings (Header header)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def Bounds (w : ℝ) (h : Header) := h.floor≤h.first ∧ h.first<h.origin+w

theorem opened (p : Parent tag) (pos : 0<w) (span : ℝ) (quote_ : Unit → Option ℝ)
    (saved : (enter w pos span p none quote_).saved=some m) : Bounds w (header p m) := by
  cases row : quote_ () with
  | none => simp [enter,row] at saved
  | some z =>
    by_cases accepted : p.lo≤z ∧ p.hi.Admits z
    · simp only [enter,row,accepted,and_self,ite_true,NativeClockMachine.advance,Option.some.injEq] at saved
      subst m
      refine ⟨accepted.1,?_⟩
      change z<(p.start w pos z span).1+w
      cases p with
      | root => exact lt_add_of_pos_right _ pos
      | localCell f =>
        have bounded := ((NativeLocalCursor.cell_exact f.active f.nominal f.lo f.hi z).mp accepted).2.1
        simp only [Parent.start]
        split
        · exact lt_add_of_pos_right _ pos
        · exact (NativeSoftBodyGridInterval.seek pos z _ (lt_trans bounded (lt_add_of_pos_right _ pos))).2.1
    · simp [enter,row,accepted] at saved

theorem ordinary {h : Header} (bound : Bounds w h) (on : OnGrid h.origin w t) (later : h.origin<t) :
    h.floor<t := by
  obtain ⟨i,eq⟩ := on
  cases i with
  | zero => simp [eq] at later
  | succ i =>
    have pos : 0<w := by
      by_contra! bad
      have no := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (i+1)) bad
      linarith
    have lower : h.origin+w≤t := by rw [eq];push_cast;nlinarith [mul_nonneg (Nat.cast_nonneg i) pos.le]
    exact (bound.1.trans_lt bound.2).trans_le lower

end UndirectedSSSP.NativeSoftBodyColdFloor
