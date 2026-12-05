import NativeSoftBodyGrowingService
import NativeSoftBodyCursorInstall

/-! A cursor crossing changes both physical heap banks. The tagged master
never reinstalls a suspended session. Leaving a warm depth first expires its
session, then detaches the tagged slot and preserves the actual suffix price. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingCrossings
open scoped NNReal
open NativeSoftBodyGrowingInput (State)
open NativeSoftBodyGrowingService (Good)
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyGrowingRestore (restored closeOne)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)

variable (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (dir : Directory n m)
variable (cursor : WarmCursor.Cursor)

def change (entering : Bool) (i : Fin m) (s : State n m b) : State n m b :=
  let bank := s.bank
  let checked := {s with bank:={bank with work:=bank.work+2}}
  if entering then
    match bank.active.get i with
    | none => restored owners headers dir cursor checked i
    | some _ =>
      let suffix := NativeWarmMaster.assign m s.cold i none
      {checked with cold:=suffix.queue,coldWork:=s.coldWork+suffix.work}
  else
    let detached := {checked with bank:=NativeSoftBodyGrowingInput.edit checked.bank ⟨i,.detach⟩}
    match bank.active.get i with
    | none => restored owners headers dir cursor detached i
    | some _ => closeOne owners headers dir cursor detached i

def cross (entering : Bool) (s : State n m b) (depth : Nat) : State n m b :=
  match NativeSoftBodyCursorInstall.group m depth with
  | none => {s with bank:={s.bank with work:=s.bank.work+1}}
  | some i => change owners headers dir cursor entering i s

def visit (step : WarmCursor.Step) (s : State n m b) : State n m b :=
  let cool := step.visit.leaving.foldl (cross owners headers dir step.cursor false) s
  step.visit.entering.foldl (cross owners headers dir step.cursor true) cool

variable {T A : Type} [DecidableEq T] (addr : Addressing T n) (body : Fin n→Option (Fin b))
variable (home : Fin n→Nat) (degree : T→Nat) (book : Book A T)

private theorem conserved (s z : State n m b) (good : Good addr body home degree book s.bank)
    (base : z.bank.base=s.bank.base) (active : z.bank.active=s.bank.active) (shared : z.bank.shared=s.bank.shared) :
    Good addr body home degree book z.bank := by
  refine ⟨?_,?_,?_⟩
  · intro i
    change NativeDonorBank.Local (z.bank.base.get i)
    rw [base];exact good.locals i
  · intro i a seen
    rw [active] at seen
    rw [base]
    exact good.held i a seen
  · rw [shared];exact good.carry

private theorem installed (s : State n m b) (good : Good addr body home degree book s.bank) (i : Fin m) :
    Good addr body home degree book (restored owners headers dir cursor s i).bank := by
  obtain ⟨base,table,shared⟩ := NativeSoftBodyGrowingRestore.fields owners headers dir cursor s i
  exact conserved addr body home degree book s _ good base table shared

theorem changed (entering : Bool) (i : Fin m) (s : State n m b) (ok : Good addr body home degree book s.bank) :
    Good addr body home degree book (change owners headers dir cursor entering i s).bank := by
  let checked := {s with bank:={s.bank with work:=s.bank.work+2}}
  have counted : Good addr body home degree book checked.bank := ⟨ok.locals,ok.held,ok.carry⟩
  cases entering with
  | false =>
    let detached := {checked with bank:=NativeSoftBodyGrowingInput.edit checked.bank ⟨i,.detach⟩}
    have good : Good addr body home degree book detached.bank := ⟨ok.locals,ok.held,ok.carry⟩
    cases seen : s.bank.active.get i with
    | none => simpa only [change,Bool.false_eq_true,if_false,seen] using
        installed owners headers dir cursor addr body home degree book detached good i
    | some a => simpa only [change,Bool.false_eq_true,if_false,seen] using
        NativeSoftBodyGrowingService.closed addr body home degree owners headers cursor book detached dir i good
  | true =>
    cases seen : s.bank.active.get i with
    | none => simpa only [change,if_true,seen] using
        installed owners headers dir cursor addr body home degree book checked counted i
    | some a => simpa only [change,if_true,seen] using counted

theorem crossed (entering : Bool) (s : State n m b) (ok : Good addr body home degree book s.bank) (ds : List Nat) :
    Good addr body home degree book (ds.foldl (cross owners headers dir cursor entering) s).bank := by
  induction ds generalizing s with
  | nil => exact ok
  | cons d ds ih =>
    cases seen : NativeSoftBodyCursorInstall.group m d with
    | none =>
      apply ih
      simpa only [cross,seen] using
        (show Good addr body home degree book {s.bank with work:=s.bank.work+1} from ⟨ok.locals,ok.held,ok.carry⟩)
    | some i =>
      apply ih
      simpa only [cross,seen] using changed owners headers dir cursor addr body home degree book entering i s ok

theorem visited (step : WarmCursor.Step) (s : State n m b) (ok : Good addr body home degree book s.bank) :
    Good addr body home degree book (visit owners headers dir step s).bank :=
  crossed owners headers dir step.cursor addr body home degree book true _
    (crossed owners headers dir step.cursor addr body home degree book false s ok step.visit.leaving) step.visit.entering

end UndirectedSSSP.NativeSoftBodyGrowingCrossings
