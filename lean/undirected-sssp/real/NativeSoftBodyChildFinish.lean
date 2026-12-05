import NativeSoftBodyGrowingAccounts
import NativeSoftBodyChildExpiry

/-! Close all native body sessions at the actual root handoff. Expiry
notifications enter the one retained bank while each disappearing child
queue is available. The final meter and archive read this same stopped pool. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyChildFinish
open NativeSoftBodyGrowingDirectory (Plan)
open NativeSoftBodyGrowingPool (Pool Ready active store)
open NativeSoftBodyGrowingBodies (width)
open NativeSoftBodyGrowingCallback (Resident)
open NativeSoftBodyChildExpiry (Context)
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyGrowingService (Good)
open NativeSoftBodyWarmProgram (Page)
open ClosedPhysicalRoot (Book)
open IndexedPassiveRetirement (Addressing)
variable (owner : Fin n→Option (Fin b)) (owners : Array Nat) (page : Page room)

def expire (d : Directory n m) (r : Resident n m b) : Resident n m b :=
  let cold := {r.cursor with previous:=0}
  let cooled := (WarmDepths.crossed 0 r.cursor.previous).foldl
    (NativeSoftBodyChildExpiry.cross owner owners page d cold false) r.state
  let final := NativeSoftBodyChildExpiry.closeList owner owners page d cold cooled (List.finRange m)
  {r with state:=final,cursor:=cold,crossings:=r.crossings+r.cursor.previous}

variable {A T : Type} [DecidableEq T] (addr : Addressing T n) (home : Fin n→Nat) (degree : T→Nat)
variable (book : Book A T) (extra : Context owner)

theorem expired (d : Directory n m) (r : Resident n m b) (good : Good addr owner home degree book r.state.bank)
    (live : extra.accept r.state.bank.shared.carry) :
    let out := expire owner owners page d r
    Good addr owner home degree book out.state.bank ∧ extra.accept out.state.bank.shared.carry := by
  let cold := {r.cursor with previous:=0}
  let rest := (WarmDepths.crossed 0 r.cursor.previous).foldl (NativeSoftBodyChildExpiry.cross owner owners page d cold false) r.state
  have first := NativeSoftBodyChildExpiry.crossed owner owners page d cold addr home degree book extra false r.state
    (WarmDepths.crossed 0 r.cursor.previous) good live
  exact NativeSoftBodyChildExpiry.closed owner owners page d cold addr home degree book extra rest (List.finRange m) first.1 first.2

variable {g : MarkTree.Tree ℝ} (plans : Vector (Plan n g) b)

def closeBody (pool : Pool n (width plans)) (j : Fin b) :=
  store pool j (expire owner owners page (plans.get j).directory (active pool j))

def stop (pool : Pool n (width plans)) := (List.finRange b).foldl (closeBody owner owners page plans) pool

theorem stopped (pool : Pool n (width plans)) (good : Ready addr owner home degree book pool) (live : extra.accept pool.current) :
    let out := stop owner owners page plans pool
    Ready addr owner home degree book out ∧ extra.accept out.current := by
  have step (p : Pool n (width plans)) (j : Fin b) (ok : Ready addr owner home degree book p) (old : extra.accept p.current) :
      let next := closeBody owner owners page plans p j
      Ready addr owner home degree book next ∧ extra.accept next.current := by
    let r := active p j
    let final := expire owner owners page (plans.get j).directory r
    have by_ := expired owner owners page addr home degree book extra (plans.get j).directory r
      ⟨ok.locals j,ok.held j,ok.observed⟩ old
    have read : (store p j final).rows.get j=final := NativeSoftBodyGrowingPool.written p.rows j final
    refine ⟨⟨by_.1.carry,?_,?_⟩,by_.2⟩
    · intro k
      by_cases same : k=j
      · subst k;change NativeSoftBodyGrowingLocals.Locals (((store p j final).rows.get j).state.bank)
        rw [read];exact by_.1.locals
      · change NativeSoftBodyGrowingLocals.Locals (((store p j final).rows.get k).state.bank)
        rw [NativeSoftBodyGrowingPool.unchanged p.rows j k final same];exact ok.locals k
    · intro k
      by_cases same : k=j
      · subst k;change NativeSoftBodyGrowingInput.Held (((store p j final).rows.get j).state.bank)
        rw [read];exact by_.1.held
      · change NativeSoftBodyGrowingInput.Held (((store p j final).rows.get k).state.bank)
        rw [NativeSoftBodyGrowingPool.unchanged p.rows j k final same];exact ok.held k
  have fold (xs : List (Fin b)) (p : Pool n (width plans)) (ok : Ready addr owner home degree book p) (old : extra.accept p.current) :
      let out := xs.foldl (closeBody owner owners page plans) p
      Ready addr owner home degree book out ∧ extra.accept out.current := by
    induction xs generalizing p with
    | nil => exact ⟨ok,old⟩
    | cons j xs ih =>
      have h := step p j ok old
      exact ih _ h.1 h.2
  exact fold _ pool good live

end UndirectedSSSP.NativeSoftBodyChildFinish
