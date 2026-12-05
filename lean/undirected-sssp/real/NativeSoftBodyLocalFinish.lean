import NativeSoftBodyLocalPool
import NativeSoftBodyHomeMeter

/-! Close each local bank once at the root boundary. The measured heap
fields and the globalized price journal refer to exactly that closed
bank. Their notifications accumulate into a single global raw carry. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyLocalFinish
open NativeSoftBodyLocalPool (Pool Good dimensions)
open NativeSoftBodyLocalTemplates (Body)
open NativeSoftBodyGrowingAccounts (Residual)
open NativeSoftBodyHomeMeter (Meter)
open NativeSoftBodyFrontierTransaction (Carry)
open MarkTree (Site)
open NativeDonorBank (set)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)

structure Saved (n b : Nat) where
  current : Carry n b
  prices : Vector (Residual n) b
  meter : Meter
  reports : Nat
  ticketCells : Nat

variable {g : MarkTree.Tree ℝ} (owner : Fin n→Option (Fin b)) (owners : Array Nat)
variable (page : NativeSoftBodyWarmProgram.Page room) (plans : Vector (Body n g) b)
variable (pool : Pool n (dimensions plans))

def close (s : Saved n b) (j : Fin b) : Saved n b :=
  let row := plans.get j
  let final := NativeSoftBodyLocalVisit.finish owners page row owner (pool.rows.get j) s.current
  ⟨final.2,set s.prices j (NativeSoftBodyLocalVisit.archive row final.1),
    NativeSoftBodyHomeMeter.record s.meter final.1.localBank,s.reports+final.1.delivered,s.ticketCells+row.global.size⟩

def run (meter : Meter) :=
  let empty : Residual n := ⟨[],[],#[],[]⟩
  let initial := {meter with bodyReads:=meter.bodyReads+pool.lookups+b,bodyWrites:=meter.bodyWrites+pool.writes+b}
  let bank : Saved n b := ⟨pool.current,Vector.replicate b empty,initial,0,0⟩
  (List.finRange b).foldl (close owner owners page plans pool) bank

def cells := ((List.finRange b).map fun j => (plans.get j).global.size).sum

theorem counted (meter : Meter) :
    (run owner owners page plans pool meter).ticketCells=cells plans := by
  have fold (xs : List (Fin b)) (s : Saved n b) :
      (xs.foldl (close owner owners page plans pool) s).ticketCells=
        s.ticketCells+(xs.map fun j => (plans.get j).global.size).sum := by
    induction xs generalizing s with
    | nil => rfl
    | cons j xs ih =>
      rw [List.foldl_cons,ih]
      change s.ticketCells+(plans.get j).global.size+_=s.ticketCells+((plans.get j).global.size+_)
      omega
  exact (fold _ _).trans (Nat.zero_add _)

variable {A T : Type} [DecidableEq T] (addr : Addressing T n) (home : Fin n→Nat) (degree : T→Nat)
variable (registered : List T) (root : Nat) (book : Book A T)

theorem good (meter : Meter) (ready : Good addr owner home degree registered root book pool.current) :
    Good addr owner home degree registered root book (run owner owners page plans pool meter).current := by
  let P := Good addr owner home degree registered root book
  have all (xs : List (Fin b)) (s : Saved n b) (ok : P s.current) :
      P (xs.foldl (close owner owners page plans pool) s).current := by
    induction xs generalizing s with
    | nil => exact ok
    | cons j tail ih =>
      apply ih
      exact (NativeSoftBodyLocalVisit.finished owners page (plans.get j) owner (pool.rows.get j) s.current P
        (NativeSoftBodyLocalPool.noted addr owner home degree registered root book) ok).1
  exact all _ _ ready

end UndirectedSSSP.NativeSoftBodyLocalFinish
