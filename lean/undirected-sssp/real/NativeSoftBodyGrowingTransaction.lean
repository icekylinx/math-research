import NativeSoftBodyGrowingDelivery

/-! Thread the growing donor's actual physical inbox into the same passive
closure and exterior transfer. The transaction retains the existing generation
guard and its revisit counters. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingTransaction
open scoped NNReal
open NativeSoftBodyGrowingDelivery (Shared)
open NativeSoftBodyFrontierTransaction (Carry Valid Scope Detailed)
open NativeSoftBodyOnlineOwner (Target)
open NativeDonorBank (Bin Local)
open ClosedPhysicalRoot (Book Ports)
open IndexedPassiveRetirement (Addressing TicketOrder)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open NativeCuts (Cut)

variable {T A V I : Type} [DecidableEq T] (addr : Addressing T n)
variable (body : Fin n → Option (Fin b)) (home : Fin n → Nat) (degree : T → Nat)

private theorem deliver_one (book : Book A T) (s : Shared n m b)
    (good : Valid addr body home degree book s.carry) (t : Target) (vote : Fin n × Bool) :
    Valid addr body home degree book (NativeSoftBodyGrowingDelivery.deliver body s t vote).carry := by
  obtain ⟨x,on⟩ := vote
  exact NativeSoftBodyGrowingDelivery.received body addr home degree book s good t (fun _ _ => on)
    (some (x,0))

theorem opened (book : Book A T) (s : Shared n m b)
    (good : Valid addr body home degree book s.carry) (bin : Bin n ℝ) (ok : Local bin)
    (cut : Cut ℝ) (region : NativeOwnerLedger.Interval) (test : Fin n→ℝ→Bool) :
    let out := NativeSoftBodyGrowingDelivery.opening body s bin cut region test
    NativeSoftBodyGrowingLifecycle.Valid bin out.1 ∧ Valid addr body home degree book out.2.2.carry := by
  have down : HeapThresholdReport.Downward (NativeSoftBodyLiveTransfer.rule cut) := by
    cases closed : cut.closed
    · simpa [NativeSoftBodyLiveTransfer.rule,closed] using HeapThresholdDrain.open_cut cut.endpoint
    · simpa [NativeSoftBodyLiveTransfer.rule,closed] using HeapThresholdDrain.closed_cut cut.endpoint
  let fresh := NativeSoftBodyInterleavedOwners.reserve s.owners bin.parent region
  let start := NativeSoftBodyGrowingLifecycle.start bin (NativeSoftBodyLiveTransfer.rule cut)
  let write (w : Shared n m b) (x : Fin n) :=
    NativeSoftBodyGrowingDelivery.deliver body w fresh.1 (x,(bin.donor.key.get x).any (test x))
  have iter (xs : List (Fin n)) (w : Shared n m b) (old : Valid addr body home degree book w.carry) :
      Valid addr body home degree book (xs.foldl write w).carry := by
    induction xs generalizing w with
    | nil => exact old
    | cons x xs ih => exact ih (write w x) (deliver_one addr body home degree book w old _ _)
  exact ⟨NativeSoftBodyGrowingLifecycle.started bin ok _ down,iter start.session.first {s with owners:=fresh.2} good⟩

theorem offered (book : Book A T) (s : Shared n m b) (good : Valid addr body home degree book s.carry)
    (bin : Bin n ℝ) (cursor : NativeSoftBodyGrowingLifecycle.Cursor n ℝ) (held : NativeSoftBodyGrowingLifecycle.Valid bin cursor)
    (t : Target) (group : Fin m) (x : Fin n) (v : ℝ) (compare : DecidableLE ℝ)
    (src : NativeSoftBodyEulerQueries.Index) (slots : Vector Nat n) (frame : NativeSoftBodyLiveTransfer.Test) :
    let out := NativeSoftBodyGrowingDelivery.offer body s t group cursor x v compare src slots frame
    NativeSoftBodyGrowingLifecycle.Valid bin out.1 ∧ Valid addr body home degree book out.2.1.carry := by
  let w := {s with checks:=s.checks+1}
  let test := NativeSoftBodyLiveTransfer.Test.admits compare src slots frame
  have ready : Valid addr body home degree book w.carry := good
  let route := s.owners.routes.get x
  by_cases skip : (route.ready || route.owner != t.parent)=true
  · simpa only [NativeSoftBodyGrowingDelivery.offer,show ((s.owners.routes.get x).ready ||
      (s.owners.routes.get x).owner != t.parent)=true from skip,if_true] using And.intro held ready
  · have take_ : ¬((s.owners.routes.get x).ready || (s.owners.routes.get x).owner != t.parent)=true := skip
    cases cell : s.owners.position.get x with
    | some j =>
      by_cases same : j=group
      · simp only [NativeSoftBodyGrowingDelivery.offer,if_neg take_,cell,if_pos same]
        exact ⟨NativeSoftBodyGrowingLifecycle.lowered bin cursor held x v,
          NativeSoftBodyGrowingDelivery.received body addr home degree book w ready t test _⟩
      · simpa only [NativeSoftBodyGrowingDelivery.offer,if_neg take_,cell,if_neg same] using And.intro held ready
    | none =>
      by_cases fresh : (s.owners.routes.get x).remaining.head?=some t.region ∧ cursor.session.opened.donor.key.get x=none
      · have admissible := NativeSoftBodyGrowingLifecycle.arrived bin cursor held x v fresh.2
        cases report : (NativeSoftBodyGrowingLifecycle.arrive cursor x v).move with
        | none => simpa only [NativeSoftBodyGrowingDelivery.offer,if_neg take_,cell,if_pos fresh,report] using
            And.intro admissible ready
        | some receipt =>
          simp only [NativeSoftBodyGrowingDelivery.offer,if_neg take_,cell,if_pos fresh,report]
          exact ⟨admissible,NativeSoftBodyGrowingDelivery.received body addr home degree book w ready t test (some receipt)⟩
      · simpa only [NativeSoftBodyGrowingDelivery.offer,if_neg take_,cell,if_neg fresh] using And.intro held ready

variable {G : Graph V ℝ≥0 I} {pt : T→V} {ports : Ports A T} {rows : GraphRows G pt}
variable (dispatch : IndexedNativeCalendar.Dispatch ports rows ra rr)

structure Output (A T : Type) (n m b : Nat) where
  bin : Bin n ℝ
  donorWork : Nat
  owners : NativeSoftBodyInterleavedOwners.State n m
  forward : List (Fin n)
  checks : Nat
  tx : Detailed A T n b

def finish (bin : Bin n ℝ) (cursor : NativeSoftBodyGrowingLifecycle.Cursor n ℝ)
    (s : Shared n m b) (order : TicketOrder T) (q : NativeSoftBodyReadyHeap.Heap order)
    (slot : Option (Fin b)) (cuts : A→Cut ℝ) (handle : A) (key : ℝ) (book : Book A T) : Output A T n m b :=
  let retired := NativeSoftBodyGrowingLifecycle.finish bin cursor
  let tx := NativeSoftBodyFrontierTransaction.transactFor addr body home dispatch
    order q slot slot cuts handle key book s.carry
  ⟨retired.1,retired.2,s.owners,s.forward,s.checks,tx⟩

theorem checked (bin : Bin n ℝ) (cursor : NativeSoftBodyGrowingLifecycle.Cursor n ℝ)
    (valid : NativeSoftBodyGrowingLifecycle.Valid bin cursor) (s : Shared n m b)
    (order : TicketOrder T) (q : NativeSoftBodyReadyHeap.Heap order)
    (empty : NativeSoftBodyHeapClosure.Empty order q) (slot : Option (Fin b)) (scope : Scope addr body order slot)
    (cuts : A→Cut ℝ) (handle : A) (key : ℝ) (book : Book A T)
    (good : Valid addr body home degree book s.carry)
    (widths : ∀ t,degree t=(rows.internal t).length) (ordered : order.entries.toList=rows.tickets)
    (narrow : ∀t,(order.positions t).length≤1) (mono : ∀t,Monotone (ports.adjust t))
    (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t) :
    let out := finish addr body home dispatch bin cursor s order q slot cuts handle key book
    let k := NativeSoftBodyGrowingLifecycle.released cursor
    let P := cursor.session.capacity
    Local out.bin ∧ k+out.bin.count=P ∧
      out.donorWork+2*HeapDeleteCost.workPotential out.bin.donor.forest≤
        2*HeapDeleteCost.workPotential bin.donor.forest+1+57*cursor.raw+523*(k*(P.log2-k.log2)+4*k) ∧
      (out.tx.book,out.tx.offers)=ClosedPhysicalRoot.work ports rows cuts handle key book ∧
      Valid addr body home degree out.tx.book out.tx.carry := by
  obtain ⟨done,_,count,paid⟩ := NativeSoftBodyGrowingLifecycle.closed bin cursor valid
  have coverage := NativeSoftBodyFrontierTransaction.frontier addr body home degree s.carry good order slot scope cuts
    (ClosedPhysicalRoot.event ports handle key book.next) rooted
  have actual := NativeSoftBodyFrontierTransaction.onFrontierFor addr body home degree dispatch widths order q empty
    ordered slot slot narrow mono cuts handle key book s.carry good coverage
  exact ⟨done,count,paid,actual.1,actual.2⟩

end UndirectedSSSP.NativeSoftBodyGrowingTransaction
