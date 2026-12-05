import NativeSoftBodyGrowingBodies
import NativeSoftBodyHomeNative
import NativeSoftBodyHomeCrossings
import NativeSoftBodyKernelSelector

/-! Carry one physical inbox across all body slots. Charge current-root
guard visits and survivor-journal visits at the selected callback, including
callbacks with no projected native donor. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyHomePool
open scoped NNReal
open NativeSoftBodyGrowingPool (Pool Ready)
open NativeSoftBodyGrowingCallback (Resident)
open NativeSoftBodyHomeCoverage (Past)
open NativeSoftBodyFrontierTransaction (Carry Valid)
open NativeCappedAuxSweep (Context Log)
open ClosedPhysicalRoot (Book)
open IndexedPassiveRetirement (Addressing)

structure State (n : Nat) (width : Fin b→Nat) where
  pool : Pool n width
  rowReads : Nat
  journalReads : Nat

variable {A T : Type} [DecidableEq T] (addr : Addressing T n) (owner : Fin n→Option (Fin b))
variable (home : Fin n→Nat) (degree : T→Nat) (registered : List T) (root : Nat)

structure Good (book : Book A T) (s : State n width) : Prop where
  banks : Ready addr owner home degree book s.pool
  past : Past addr owner home registered (root+1) s.pool.current
  parked : NativeSoftBodyParkedGuard.Parked s.pool.current
  noRowScan : s.rowReads=0

def context (width : Fin b→Nat) : Context (Log A T g) (State n width) :=
  ⟨fun _ => True,fun log s => Good addr owner home degree registered root log.2 s⟩

def install (j : Fin b) (s : State n width) (r : Resident n (width j) b) (reads journal : Nat) : State n width :=
  ⟨NativeSoftBodyGrowingPool.store s.pool j r,s.rowReads+reads,s.journalReads+journal⟩

theorem installed (j : Fin b) (s : State n width) (r : Resident n (width j) b) (reads journal : Nat)
    (book after_ : Book A T) (old : Good addr owner home degree registered root book s)
    (fresh : NativeSoftBodyGrowingService.Good addr owner home degree after_ r.state.bank)
    (pending : Past addr owner home registered (root+1) r.state.bank.shared.carry)
    (parked : NativeSoftBodyParkedGuard.Parked r.state.bank.shared.carry) (zero : reads=0) :
    Good addr owner home degree registered root after_ (install j s r reads journal) := by
  refine ⟨⟨fresh.carry,?_,?_⟩,pending,parked,by change s.rowReads+reads=0;rw [old.noRowScan,zero]⟩
  · intro i
    change NativeSoftBodyGrowingLocals.Locals ((s.pool.rows.write j r).get i).state.bank
    by_cases eq : i=j
    · subst i;rw [NativeSoftBodyGrowingPool.written];exact fresh.locals
    · rw [NativeSoftBodyGrowingPool.unchanged _ _ _ _ eq];exact old.banks.locals i
  · intro i
    change NativeSoftBodyGrowingInput.Held ((s.pool.rows.write j r).get i).state.bank
    by_cases eq : i=j
    · subst i;rw [NativeSoftBodyGrowingPool.written];exact fresh.held
    · rw [NativeSoftBodyGrowingPool.unchanged _ _ _ _ eq];exact old.banks.held i

def raw (s : State n width) (c : Carry n b) (reads journal : Nat) : State n width :=
  ⟨{s.pool with current:=c,lookups:=s.pool.lookups+1},s.rowReads+reads,s.journalReads+journal⟩

theorem raw_valid (s : State n width) (c : Carry n b) (reads journal : Nat) (book after_ : Book A T)
    (old : Good addr owner home degree registered root book s) (valid : Valid addr owner home degree after_ c)
    (past : Past addr owner home registered (root+1) c) (parked : NativeSoftBodyParkedGuard.Parked c) (zero : reads=0) :
    Good addr owner home degree registered root after_ (raw s c reads journal) :=
  ⟨⟨valid,old.banks.locals,old.banks.held⟩,past,parked,by change s.rowReads+reads=0;rw [old.noRowScan,zero]⟩

end UndirectedSSSP.NativeSoftBodyHomePool
