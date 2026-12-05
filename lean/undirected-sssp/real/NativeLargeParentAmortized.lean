import NativeLargeAlignmentPrices
import Mathlib.Tactic.Linarith

/-! Charge the first alignment and all later clipped frames to one
installed reserve. Each caller contributes only a constant in this local
potential inequality, including failed cold admissions. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeParentAmortized
open NativeClockMachine (Memo Parent)
open NativeLargeMountedPrograms (Operator)
open NativeLargeParentClock (Visit plan requests)
variable {B D : Type}
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false

def spent {o : Option (Operator B D)} (v : Visit o) := v.tests+v.setup+v.probes+v.frames.length

def remaining (op : Operator B D) (m : Memo) :=
  NativeLocalCursor.credit ⟨op.width,op.positive,m.cap⟩ m.next

def credit : Option (Operator B D)→Option Memo→ℝ
  | none,_ => 0
  | some op,none => 3*((op.span:ℝ)/op.width+3)
  | some op,some mem => 2*(remaining op mem:ℝ)

theorem nonnegative (o : Option (Operator B D)) (m : Option Memo) : 0≤credit o m := by
  cases o with
  | none => exact le_rfl
  | some op =>
    cases m with
    | none => exact mul_nonneg (by norm_num) (add_nonneg (div_nonneg op.span.coe_nonneg op.positive.le) (by norm_num))
    | some mem => exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)

private theorem advanced (op : Operator B D) {tag : Option ℝ} (parent : Parent tag) (old : Memo) (tested setup : Nat) :
    let v := requests op (NativeClockMachine.advance op.width op.positive parent old tested setup)
    (spent v:ℝ)+credit (some op) v.cursor≤(tested:ℝ)+setup+2*(remaining op old:ℝ)+2 := by
  let g : NativeLocalCursor.Grid := ⟨op.width,op.positive,old.cap⟩
  let scan := NativeLocalCursor.resume g parent.lo parent.hi old.next
  have bounds := NativeLocalCursor.resumed g parent.lo parent.hi old.next
  have left : scan.probes+NativeLocalCursor.credit g scan.next≤NativeLocalCursor.credit g old.next+1 := bounds.1
  have right : scan.cells.length≤scan.probes := bounds.2
  have work : tested+setup+scan.probes+scan.cells.length+2*NativeLocalCursor.credit g scan.next ≤
      tested+setup+2*NativeLocalCursor.credit g old.next+2 := by omega
  simpa only [spent,requests,NativeClockMachine.advance,List.length_map,credit,remaining,scan,g,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat] using (show ((tested+setup+scan.probes+scan.cells.length+2*NativeLocalCursor.credit g scan.next:Nat):ℝ)≤
      ((tested+setup+2*NativeLocalCursor.credit g old.next+2:Nat):ℝ) from by exact_mod_cast work)

theorem paid (o : Option (Operator B D)) {tag : Option ℝ} (parent : Parent tag) (cursor : Option Memo)
    (minimum : Unit→Option ℝ) :
    let v := plan parent cursor minimum o
    (spent v:ℝ)+credit o v.cursor≤credit o cursor+3 := by
  cases o with
  | none => norm_num [plan,spent,credit]
  | some op =>
    cases cursor with
    | some old =>
      exact (advanced op parent old 0 0).trans (by simp [credit];linarith)
    | none =>
      cases value : minimum () with
      | none => simp [plan,NativeClockMachine.enter,value,requests,spent,credit]
      | some z =>
        by_cases hit : parent.lo≤z ∧ parent.hi.Admits z
        · have before := NativeLargeAlignmentPrices.opening op.width op.positive op.span op.span.coe_nonneg parent z hit
          let pair := parent.start op.width op.positive z op.span
          let mem : Memo := ⟨z,pair.1,min (z+op.span) parent.cap,some pair.1⟩
          have quotient : ((op.span:ℝ)+3*op.width)/op.width=(op.span:ℝ)/op.width+3 := by
            field_simp [op.positive.ne']
          have bank : (remaining op mem:ℝ)≤(op.span:ℝ)/op.width+3 := by
            rw [←quotient]
            exact (le_div_iff₀ op.positive).mpr before.1
          have lookup : (pair.2:ℝ)≤(op.span:ℝ)/op.width+3 := by
            rw [←quotient]
            exact (le_div_iff₀ op.positive).mpr before.2
          have cost := advanced op parent mem 1 pair.2
          simp only [plan,NativeClockMachine.enter,value,ite_eq_left hit]
          change (spent (requests op (NativeClockMachine.advance op.width op.positive parent mem 1 pair.2)):ℝ)+
            credit (some op) (requests op (NativeClockMachine.advance op.width op.positive parent mem 1 pair.2)).cursor≤
            3*((op.span:ℝ)/op.width+3)+3
          norm_num only [Nat.cast_one] at cost
          linarith only [cost,lookup,bank]
        · simp [plan,NativeClockMachine.enter,value,hit,requests,spent,credit]

end UndirectedSSSP.NativeLargeParentAmortized
