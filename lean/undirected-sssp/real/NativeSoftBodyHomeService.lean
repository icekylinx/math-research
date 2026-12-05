import NativeSoftBodyHomeJournals
import NativeSoftBodyHomeDirectory

/-! A single physical transaction using the root's actual registered
body row. Older survivors are supplied by the rolling root calendar.
The counters expose the per-callback cost of the current-root row and
the additional pass over the actual internal and exterior journals. -/

noncomputable section
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeSoftBodyHomeService
open scoped NNReal
open NativeSoftBodyFrontierTransaction (Carry Valid Detailed Scope)
open NativeSoftBodyHomeCoverage (Past)
open IndexedPassiveRetirement (Addressing TicketOrder)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open ClosedPhysicalRoot (Book Ports)
open NativeCuts (Cut)

structure Result (A T : Type) (n b : Nat) where
  tx : Detailed A T n b
  retained : Carry n b
  rowReads : Nat
  journalReads : Nat

variable {A T V I : Type} [DecidableEq T] {G : Graph V ℝ≥0 I} {pt : T→V} {ports : Ports A T} {rows : GraphRows G pt}
variable (addr : Addressing T n) (owner : Fin n→Option (Fin b)) (home : Fin n→Nat)
variable (degree : T→Nat) (order : TicketOrder T) (body : Option (Fin b)) (q : NativeSoftBodyReadyHeap.Heap order)
variable (cuts : A→Cut ℝ) (a : A) (key : ℝ) (book : Book A T)
variable (dispatch : IndexedNativeCalendar.Dispatch ports rows ra rr)

def run (tab : Vector (List (NativeSoftBodyHomeCalendar.Event n)) b) (s : Carry n b) : Result A T n b :=
  let row := body.elim [] tab.get
  let tx := NativeSoftBodyHomeFrontier.run addr owner home book ports order cuts a key dispatch body q s row
  let journal := tx.touched++tx.receipts
  let kept := NativeSoftBodyHomeJournals.share addr owner home ports.root tx.carry journal
  ⟨tx,kept,row.length,journal.length⟩

private theorem supplied (s : Carry n b) (valid : Valid addr owner home degree book s)
    (xs : List (NativeSoftBodyHomeCalendar.Event n)) (tickets : List T) (root : Nat)
    (old : Past addr owner home tickets root s) :
    Past addr owner home tickets root (NativeSoftBodyHomeCalendar.send owner s xs) := by
  have sent := NativeSoftBodyHomeCalendar.sent addr owner home degree book s valid xs
  have same : (NativeSoftBodyHomeCalendar.send owner s xs).storage=s.storage :=
    NativeSoftBodyHomeCoverage.storage owner 1 (⟨[xs],0,0⟩ : NativeSoftBodyHomeCalendar.Cursor n) s
  intro t seen j owns passed live z raw
  rw [same] at live raw
  exact (sent.2.2 _ j).mpr (.inl (old t seen j owns passed live z raw))

theorem checked (empty : NativeSoftBodyHeapClosure.Empty order q) (widths : ∀t,degree t=(rows.internal t).length)
    (ordered : order.entries.toList=rows.tickets) (narrow : ∀t,(order.positions t).length≤1)
    (mono : ∀t,Monotone (ports.adjust t)) (registered : List T) (s : Carry n b) (valid : Valid addr owner home degree book s)
    (past : Past addr owner home registered ports.root s) (scoped : Scope addr owner order body)
    (subset : ∀t∈order.entries.toList,t∈registered) (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t)
    (cur : Fin r) (date : cur.val=ports.root) :
    let full := NativeSoftBodyHomeDirectory.table addr home r registered
    let tab := NativeSoftBodyHomeDirectory.rows owner home cur full
    let out := run addr owner home order body q cuts a key book dispatch tab s
    (out.tx.book,out.tx.offers)=ClosedPhysicalRoot.work ports rows cuts a key book ∧
      Valid addr owner home degree out.tx.book out.retained ∧
      Past addr owner home registered ports.root out.retained ∧
      out.retained.revisits=s.revisits ∧ out.retained.futureRevisits=s.futureRevisits ∧
      out.rowReads=(body.elim [] tab.get).length ∧ out.journalReads=out.tx.touched.length+out.tx.receipts.length := by
  let full := NativeSoftBodyHomeDirectory.table addr home r registered
  let tab := NativeSoftBodyHomeDirectory.rows owner home cur full
  let row := body.elim [] tab.get
  have today (t : T) (inside : t∈order.entries.toList) (eq : home (addr.slot t)=ports.root) :
      (ports.root,addr.slot t)∈row := by
    obtain ⟨j,at_,belongs⟩ := scoped t inside
    rw [←date]
    change (_,_)∈body.elim [] tab.get
    rw [at_]
    exact NativeSoftBodyHomeDirectory.source addr owner home registered cur j t (subset t inside) belongs (eq.trans date.symm)
  let prep := NativeSoftBodyHomeFrontier.supply addr owner book ports order cuts a key s row
  let tx := NativeSoftBodyHomeFrontier.run addr owner home book ports order cuts a key dispatch body q s row
  have first := NativeSoftBodyHomeFrontier.found addr owner home degree book ports order cuts a key body registered s valid past
    scoped subset rooted row today
  have act := NativeSoftBodyHomeFrontier.checked addr owner home degree book ports order cuts a key dispatch body q empty widths
    ordered narrow mono registered s valid past scoped subset rooted row today
  have older : Past addr owner home registered ports.root prep :=
    supplied addr owner home degree book s valid _ registered ports.root past
  have end_ := NativeSoftBodyHomeJournals.posted addr owner home degree order body cuts a key book dispatch q empty prep first.1
    registered older first.2.1 act.2.1
  exact ⟨act.1,end_.1,end_.2.1,act.2.2.1,act.2.2.2,rfl,List.length_append⟩

end UndirectedSSSP.NativeSoftBodyHomeService
