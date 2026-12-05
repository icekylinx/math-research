import NativeSoftBodyHomeService

/-! Close the physical callback directly from the ready inbox. The first
home notification also covers the current root. Requeue only live raw
tickets in the current internal and exterior journals. Reinspection of a
survivor remains part of the measured journal and arrival traffic. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyCurrentInbox
open scoped NNReal
open NativeSoftBodyFrontierTransaction (Carry Valid Scope)
open NativeSoftBodyHomeCoverage (Past)
open NativeSoftBodyQuietClosure (Enough)
open IndexedPassiveRetirement (Addressing TicketOrder)
open ClosedPhysicalRoot (Book Ports)
open NativeCuts (Cut)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
variable {A T V I : Type} [DecidableEq T] {G : Graph V ℝ≥0 I} {pt : T→V}
variable (addr : Addressing T n) (owner : Fin n→Option (Fin b)) (home : Fin n→Nat)
variable (degree : T→Nat) (order : TicketOrder T) (body : Option (Fin b)) (q : NativeSoftBodyReadyHeap.Heap order)
variable (cuts : A→Cut ℝ) (a : A) (key : ℝ) (book : Book A T) {ports : Ports A T} {rows : GraphRows G pt}
variable (dispatch : IndexedNativeCalendar.Dispatch ports rows ra rr)

theorem enough (registered : List T) (s : Carry n b) (all : Past addr owner home registered (ports.root+1) s)
    (scope : Scope addr owner order body) (subset : ∀t∈order.entries.toList,t∈registered)
    (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t) : Enough addr order body cuts a key book ports s := by
  classical
  intro t listed z read
  obtain ⟨j,here,owns⟩ := scope t listed
  obtain ⟨alive,raw,pass⟩ := RawRetirement.eligible_some.mp read
  let f := ClosedPhysicalRoot.event ports a key book.next
  change ClosedPhysicalRoot.gate ports cuts f t z=true at pass
  have due : home (addr.slot t)≤ports.root :=
    (rooted t).trans ((of_decide_eq_true pass).elim Nat.le_of_lt (fun h => h.1.le))
  have active := all t (subset t listed) j owns (Nat.lt_succ_of_le due) alive z raw
  subst body
  exact List.mem_map.mpr ⟨addr.slot t,List.mem_append_left _ active,addr.decode_slot t⟩

def run (s : Carry n b) : NativeSoftBodyHomeService.Result A T n b :=
  let tx := NativeSoftBodyFrontierTransaction.transactFor addr owner home dispatch order q body none cuts a key book s
  let journal := tx.touched++tx.receipts
  let kept := NativeSoftBodyHomeJournals.share addr owner home (ports.root+1) tx.carry journal
  ⟨tx,kept,0,journal.length⟩

theorem checked (empty : NativeSoftBodyHeapClosure.Empty order q) (widths : ∀t,degree t=(rows.internal t).length)
    (ordered : order.entries.toList=rows.tickets) (narrow : ∀t,(order.positions t).length≤1)
    (mono : ∀t,Monotone (ports.adjust t)) (registered : List T) (s : Carry n b) (ok : Valid addr owner home degree book s)
    (all : Past addr owner home registered (ports.root+1) s) (scope : Scope addr owner order body)
    (subset : ∀t∈order.entries.toList,t∈registered) (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t) :
    let out := run addr owner home order body q cuts a key book dispatch s
    (out.tx.book,out.tx.offers)=ClosedPhysicalRoot.work ports rows cuts a key book ∧
      Valid addr owner home degree out.tx.book out.retained ∧ Past addr owner home registered (ports.root+1) out.retained ∧
      out.retained.revisits=s.revisits ∧ out.retained.futureRevisits=s.futureRevisits ∧
      out.rowReads=0 ∧ out.journalReads=out.tx.touched.length+out.tx.receipts.length := by
  have found := enough addr owner home order body cuts a key book registered s all scope subset rooted
  have actual := NativeSoftBodyFrontierTransaction.onFrontierFor addr owner home degree dispatch widths order q empty ordered
    body none narrow mono cuts a key book s ok found
  have kept := NativeSoftBodyHomeJournals.postedAt addr owner home degree order body cuts a key book dispatch (ports.root+1)
    q empty s ok registered all found actual.2
  exact ⟨actual.1,kept.1,kept.2.1,rfl,rfl,rfl,List.length_append⟩

theorem requeued (s : Carry n b) :
    let out := run addr owner home order body q cuts a key book dispatch s
    out.retained.arrivals=out.tx.carry.arrivals+(NativeSoftBodyHomeJournals.surviving addr home (ports.root+1)
      out.tx.carry (out.tx.touched++out.tx.receipts)).length := rfl

end UndirectedSSSP.NativeSoftBodyCurrentInbox
