import NativeOrdinaryContinuationWork

/-! Bound the combined work of one actual group lifetime in units of
its own width. The exterior sequence can omit arbitrary tickets. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryGroupLifetime
open NativeOrdinaryContinuationWork (Work Event drive)
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
set_option quotPrecheck false

def operations (w : Work) := w.tests+w.setup+w.probes+w.emitted

theorem combine (w : Work) (v : Nat) (unit span : ℝ) (positive : 0<unit)
    (tests : w.tests≤v) (setup : (w.setup:ℝ)*unit≤span+3*unit)
    (emitted : (w.emitted:ℝ)*unit≤2*(span+3*unit))
    (probes : (w.probes:ℝ)*unit≤span+3*unit+(v:ℝ)*unit) :
    (operations w:ℝ)*unit≤4*(span+3*unit)+2*(v:ℝ)*unit := by
  have visits := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr tests : (w.tests:ℝ)≤v) positive.le
  simp only [operations,Nat.cast_add,add_mul]
  linarith only [visits,setup,emitted,probes]

theorem cold (unit span : ℝ) (positive : 0<unit) (events : List Event)
    (issued : (events.map Prod.fst).Sublist (List.range
      (NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r))))
    (within : unit≤(NativeBranchPieceScan.compile P r saved).width) (reserve : 0≤span) :
    (operations (drive P r saved unit positive span events none):ℝ)≤
      4*(span/unit+3)+2*events.length := by
  obtain ⟨tests,setup,emitted,probes⟩ := NativeOrdinaryContinuationWork.cold P r saved unit positive span events issued within reserve
  have bound := combine _ events.length unit span positive tests setup emitted probes
  have measured := (le_div_iff₀ positive).mpr bound
  convert measured using 1 <;> field_simp <;> ring

end UndirectedSSSP.NativeOrdinaryGroupLifetime
