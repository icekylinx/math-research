import NativeSoftBodyGrowingCrossings

/-! Entering and leaving native warm ranges changes the relevant local
heaps and cursor sessions while retaining the same global inbox. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyHomeCrossings
open NativeSoftBodyGrowingCrossings (change cross visit)
open NativeSoftBodyGrowingInput (State edit)
open NativeSoftBodyFusedRoster (Directory)
variable (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (dir : Directory n m)
variable (cursor : WarmCursor.Cursor)

theorem changed (enter : Bool) (i : Fin m) (s : State n m b) :
    (change owners headers dir cursor enter i s).bank.shared=s.bank.shared := by
  let counted := {s with bank:={s.bank with work:=s.bank.work+2}}
  let detached := {counted with bank:=edit counted.bank ⟨i,.detach⟩}
  have detached_eq : detached.bank.shared=s.bank.shared := rfl
  cases enter with
  | true =>
    cases held : s.bank.active.get i with
    | none =>
      simpa only [change,ite_true,held] using
        (NativeSoftBodyGrowingRestore.fields owners headers dir cursor counted i).2.2
    | some a => simp [change,held]
  | false =>
    cases held : s.bank.active.get i with
    | none =>
      simpa only [change,Bool.false_eq_true,ite_false,held] using
        ((NativeSoftBodyGrowingRestore.fields owners headers dir cursor detached i).2.2.trans detached_eq)
    | some a =>
      simpa only [change,Bool.false_eq_true,ite_false,held] using
        ((NativeSoftBodyGrowingRestore.closed owners headers dir cursor detached i).2.1.trans detached_eq)

theorem walked (enter : Bool) (s : State n m b) (xs : List Nat) :
    (xs.foldl (cross owners headers dir cursor enter) s).bank.shared=s.bank.shared := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    apply (ih (cross owners headers dir cursor enter s x)).trans
    cases group : NativeSoftBodyCursorInstall.group m x with
    | none => simp [cross,group]
    | some i => simpa only [cross,group] using changed owners headers dir cursor enter i s

theorem same (step : WarmCursor.Step) (s : State n m b) :
    (visit owners headers dir step s).bank.shared=s.bank.shared :=
  (walked owners headers dir step.cursor true _ step.visit.entering).trans
    (walked owners headers dir step.cursor false s step.visit.leaving)

end UndirectedSSSP.NativeSoftBodyHomeCrossings
