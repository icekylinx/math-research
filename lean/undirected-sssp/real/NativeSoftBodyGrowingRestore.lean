import NativeSoftBodyGrowingHook
import NativeSoftBodyGrowingPoll

/-! The physical sweep records the temporary nonmatching winners. Expire precisely
their live sessions, consume each stale handle list once, and restore the current
minimum in the appropriate warm or suffix heap. A change to another active
owner is unnecessary. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingRestore
open NativeSoftBodyGrowingInput (State Held)
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyGrowingAt (Session Bank)
open NativeDonorBank (set read_set)
open NativeSoftBodyFusedIntake (GroupRow)
open HandledHeap (Site)

def restored (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (d : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m b) (i : Fin m) : State n m b :=
  let row := d.rows.get i
  let low := NativeWarmInstall.minimum (s.bank.base.get i)
  if row.depth≤cursor.previous then
    let suffix := NativeWarmMaster.assign m s.cold i none
    let master := match low,NativeSoftBodyFusedIntake.read owners headers row with
      | some w,some h =>
        if 0<row.width then NativeSoftBodyGrowingInput.edit s.bank
          ⟨i,.install (NativeSoftBodyWarmOpenings.resident h row.left row.depth row.width w .tentative)⟩
        else s.bank
      | _,_ => s.bank
    ⟨master,suffix.queue,s.coldWork+suffix.work⟩
  else
    let suffix := NativeWarmMaster.assign m s.cold i low
    ⟨s.bank,suffix.queue,s.coldWork+suffix.work⟩

def closeOne (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (d : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m b) (i : Fin m) : State n m b :=
  match s.bank.active.get i with
  | none => {s with bank:={s.bank with work:=s.bank.work+1}}
  | some active =>
    let out := NativeSoftBodyGrowingLifecycle.finish (s.bank.base.get i) active.local_
    let bank := {s.bank with
      base:=set s.bank.base i out.1
      active:=set s.bank.active i none
      work:=s.bank.work+2+out.2}
    restored owners headers d cursor {s with bank:=bank} i

theorem fields (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (d : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m b) (i : Fin m) :
    let out := restored owners headers d cursor s i
    out.bank.base=s.bank.base ∧ out.bank.active=s.bank.active ∧ out.bank.shared=s.bank.shared := by
  by_cases warm : (d.rows.get i).depth≤cursor.previous
  · cases low : NativeWarmInstall.minimum (s.bank.base.get i) <;>
      cases hdr : NativeSoftBodyFusedIntake.read owners headers (d.rows.get i) <;>
      by_cases width : 0<(d.rows.get i).width <;>
      simp only [restored,warm,ite_true,low,hdr,width,ite_false] <;> exact ⟨by first | rfl | trivial,by first | rfl | trivial,by first | rfl | trivial⟩
  · simp only [restored,warm,ite_false];exact ⟨by first | rfl | trivial,by first | rfl | trivial,by first | rfl | trivial⟩

theorem closed (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (d : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m b) (i : Fin m) :
    let out := closeOne owners headers d cursor s i
    out.bank.active.get i=none ∧ out.bank.shared=s.bank.shared ∧
      (∀j,j≠i → out.bank.active.get j=s.bank.active.get j ∧ out.bank.base.get j=s.bank.base.get j) ∧
      (∀a,s.bank.active.get i=some a → out.bank.base.get i=(NativeSoftBodyGrowingLifecycle.finish (s.bank.base.get i) a.local_).1) := by
  cases entry : s.bank.active.get i with
  | none => simp [closeOne,entry]
  | some a =>
    let out := NativeSoftBodyGrowingLifecycle.finish (s.bank.base.get i) a.local_
    let bank := {s.bank with
      base:=set s.bank.base i out.1
      active:=set s.bank.active i none
      work:=s.bank.work+2+out.2}
    obtain ⟨bins,table,shared⟩ := fields owners headers d cursor {s with bank:=bank} i
    simp only [closeOne,entry]
    change (restored owners headers d cursor {s with bank:=bank} i).bank.active.get i=none ∧ _
    rw [table,shared,bins]
    refine ⟨(read_set _ i i _).trans (ite_eq_left rfl),rfl,?_,?_⟩
    · intro j ne
      exact ⟨(read_set _ i j _).trans (ite_eq_right ne),(read_set _ i j _).trans (ite_eq_right ne)⟩
    · intro a' eq
      obtain rfl := Option.some.inj eq
      exact (read_set _ i i _).trans (ite_eq_left rfl)

theorem paid (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (d : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m b) (held : Held s.bank)
    (i : Fin m) (session : Session n) (started : s.bank.active.get i=some session) :
    let out := closeOne owners headers d cursor s i
    let k := NativeSoftBodyGrowingLifecycle.released session.local_
    let P := session.local_.session.capacity
    let native := NativeSoftBodyGrowingLifecycle.finish (s.bank.base.get i) session.local_
    NativeDonorBank.Local (out.bank.base.get i) ∧ k+(out.bank.base.get i).count=P ∧
      native.2+2*HeapDeleteCost.workPotential (out.bank.base.get i).donor.forest ≤
        2*HeapDeleteCost.workPotential (s.bank.base.get i).donor.forest+1+57*session.local_.raw+
          523*(k*(P.log2-k.log2)+4*k) := by
  obtain ⟨valid,_,count,cost⟩ := NativeSoftBodyGrowingLifecycle.closed _ _ (held i session started)
  have placed := (closed owners headers d cursor s i).2.2.2 session started
  dsimp only
  rw [placed]
  exact ⟨valid,count,cost⟩

def closeList (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (d : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m b) (xs : List (Fin m)) :=
  xs.foldl (closeOne owners headers d cursor) s

theorem shared (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (d : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m b) (xs : List (Fin m)) :
    (closeList owners headers d cursor s xs).bank.shared=s.bank.shared := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih => exact (ih _).trans (closed owners headers d cursor s i).2.1

theorem read (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (d : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m b) (xs : List (Fin m)) (i : Fin m) :
    (closeList owners headers d cursor s xs).bank.active.get i=if i∈xs then none else s.bank.active.get i := by
  induction xs generalizing s with
  | nil => simp [closeList]
  | cons j js ih =>
    let next := closeOne owners headers d cursor s j
    change (closeList owners headers d cursor next js).bank.active.get i=_
    rw [ih]
    by_cases hit : i∈js
    · simp [hit]
    · by_cases same : i=j
      · subst i
        simp only [List.mem_cons_self,ite_true,hit,ite_false]
        exact (closed owners headers d cursor s j).1
      · simp only [List.mem_cons,hit,same,false_or,ite_false]
        exact ((closed owners headers d cursor s j).2.2.1 i same).1

end UndirectedSSSP.NativeSoftBodyGrowingRestore
