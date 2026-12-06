import NativeSoftBodyDonorSources

/-! A matched donor remains live between callbacks. The expiry callback
uses its returned inbox and then runs the physical passive closure and
exterior transfer once. The existing two-generation guard covers the
tickets outside this particular matched donor. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeSoftBodyMatchedTransaction
open scoped NNReal
open NativeSoftBodyFusedDonor (State)
open NativeSoftBodyFusedLedger (Sound Receipt)
open NativeSoftBodyFusedIntake (GroupRow)
open NativeSoftBodyMatchedDonor (Pending)
open NativeSoftBodyLiveTransfer (Offer)
open NativeSoftBodyFrontierTransaction (Carry Valid Detailed Scope)
open NativeSoftBodyExpiryKeys (Sources Quoted)
open NativeOwnerLedger (Interval)
open NativeCuts (Cut)
open IndexedPassiveRetirement (Addressing TicketOrder)
open ClosedPhysicalRoot (Book Ports)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)

def receive_append (t : NativeSoftBodyOnlineOwner.Target) (p : Pending n m) (a b : List (Offer n)) :
    NativeSoftBodyMatchedDonor.receive t p (a++b)=
      NativeSoftBodyMatchedDonor.receive t (NativeSoftBodyMatchedDonor.receive t p a) b := by
  induction a generalizing p with
  | nil => rfl
  | cons x xs ih => exact ih _

variable {T A V I : Type} [DecidableEq T] (addr : Addressing T n) (owner : Fin n→Option (Fin b))
variable (home : Fin n→Nat) (degree : T→Nat)
variable {G : Graph V ℝ≥0 I} {pt : T→V} {ports : Ports A T} {rows : GraphRows G pt}

def quote (s : State n m) (i : Fin m) (region : Interval) (p : Pending n m) (c : Carry n b)
    (body : Fin b) (test : Fin n→ℝ→Bool) (ports : Ports A T) :=
  NativeSoftBodyMatchedDonor.receive (NativeSoftBodyLiveTransfer.target s.world i region) p
    (NativeSoftBodyExpiryGate.quotes addr ports c.inbox body c.storage test)

def Priced (ports : Ports A T) (c : Carry n b) (s : State n m) (i : Fin m) (cap : Cut ℝ) (region : Interval)
    (test : Fin n→ℝ→Bool) (p : Pending n m) : Prop :=
  ∃xs,p=NativeSoftBodyMatchedInbox.receive s i cap region test xs ∧
    NativeSoftBodyExpiryGate.Witnessed addr ports c.storage xs

theorem opening (ports : Ports A T) (c : Carry n b) (s : State n m) (i : Fin m) (cap : Cut ℝ)
    (region : Interval) (test : Fin n→ℝ→Bool) :
    Priced addr ports c s i cap region test (NativeSoftBodyMatchedDonor.open_ s i cap region test) :=
  ⟨[],rfl,by intro x k h;contradiction⟩

theorem quoted (ports : Ports A T) (c : Carry n b) (s : State n m) (i : Fin m) (cap : Cut ℝ)
    (region : Interval) (test : Fin n→ℝ→Bool) (p : Pending n m) (past : Priced addr ports c s i cap region test p)
    (body : Fin b) (now : Fin n→ℝ→Bool) :
    Priced addr ports c s i cap region test (quote addr s i region p c body now ports) := by
  obtain ⟨xs,eq,old⟩ := past
  let ys := NativeSoftBodyExpiryGate.quotes addr ports c.inbox body c.storage now
  refine ⟨xs++ys,?_,NativeSoftBodyExpiryGate.append addr ports old
    (NativeSoftBodyExpiryGate.observed addr ports c.inbox body c.storage now)⟩
  rw [eq]
  exact (receive_append _ _ xs ys).symm

theorem moved (ports : Ports A T) (mono : ∀t,Monotone (ports.adjust t)) (a b : Carry n bodyCount)
    (small : NativeSoftBodyExpiryWrites.Bounds addr a.storage b.storage)
    (s : State n m) (i : Fin m) (cap : Cut ℝ) (region : Interval) (test : Fin n→ℝ→Bool) (p : Pending n m)
    (past : Priced addr ports a s i cap region test p) : Priced addr ports b s i cap region test p := by
  obtain ⟨xs,old,history⟩ := past
  exact ⟨xs,old,NativeSoftBodyExpiryGate.carry addr ports mono small history⟩

variable (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (groups : Vector GroupRow m)

def presented (c : Carry n b) (closed : NativeSoftBodyMatchedInbox.Result n m b) : Carry n b :=
  {c with inbox:=closed.inbox,arrivals:=c.arrivals+closed.donor.bill.released}

structure Output (A T : Type) (n m b : Nat) where
  occurrence : NativeSoftBodyMatchedInbox.Result n m b
  tx : Detailed A T n b

variable (dispatch : IndexedNativeCalendar.Dispatch ports rows ra rr)

def run (s : State n m) (i : Fin m) (region : Interval) (active : Pending n m)
    (order : TicketOrder T) (q : NativeSoftBodyReadyHeap.Heap order) (body : Option (Fin b)) (cuts : A→Cut ℝ)
    (handle : A) (key : ℝ) (book : Book A T) (c : Carry n b) : Output A T n m b :=
  let finished := NativeSoftBodyMatchedInbox.close addr owner owners headers groups s i region active c.inbox
  let ready := presented c finished
  let tx := NativeSoftBodyFrontierTransaction.transactFor addr owner home dispatch order q body body cuts handle key book ready
  ⟨finished,tx⟩

theorem checked (s : State n m) (good : Sound groups s) (i : Fin m) (cap : Cut ℝ) (region : Interval)
    (test : Fin n→ℝ→Bool) (active : Pending n m)
    (order : TicketOrder T) (q : NativeSoftBodyReadyHeap.Heap order) (empty : NativeSoftBodyHeapClosure.Empty order q)
    (body : Option (Fin b)) (assigned : Scope addr owner order body) (cuts : A→Cut ℝ) (handle : A) (key : ℝ)
    (book : Book A T) (c : Carry n b) (ok : Valid addr owner home degree book c)
    (priced : Priced addr ports c s i cap region test active)
    (previous : Sources (Quoted ports addr c.storage) s.world.donors)
    (widths : ∀t,degree t=(rows.internal t).length) (ordered : order.entries.toList=rows.tickets)
    (narrow : ∀t,(order.positions t).length≤1) (mono : ∀t,Monotone (ports.adjust t))
    (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t) :
    let out := run addr owner home owners headers groups dispatch s i region active order q body cuts handle key book c
    Sound groups out.occurrence.donor.state ∧ Receipt s out.occurrence.donor.state out.occurrence.donor.bill ∧
      (out.tx.book,out.tx.offers)=ClosedPhysicalRoot.work ports rows cuts handle key book ∧
      Valid addr owner home degree out.tx.book out.tx.carry ∧
      Sources (Quoted ports addr out.tx.carry.storage) out.occurrence.donor.state.world.donors := by
  obtain ⟨xs,formed,history⟩ := priced
  subst active
  let busy := NativeSoftBodyMatchedInbox.receive s i cap region test xs
  let finish := NativeSoftBodyMatchedInbox.close addr owner owners headers groups s i region busy c.inbox
  let ready := presented c finish
  have transfer := NativeSoftBodyMatchedInbox.checked addr owner owners headers groups s good i cap region test xs c.inbox ok.base.2.1
  have readyOK : Valid addr owner home degree book ready := by
    have bill := transfer.2.2.2.1
    have past := ok.base.2.2
    have notices := (NativeSoftBodyNotifications.collected addr owner
      ((NativeSoftBodyDonorJournal.handles finish.hooks).map addr.decode) c.inbox ok.base.2.1).2.2
    refine {ok with base:=⟨ok.base.1,transfer.2.2.1,?_⟩,covers:=?_}
    · change NativeSoftBodyPending.volume finish.inbox+c.drained≤c.arrivals+finish.donor.bill.released
      change NativeSoftBodyPending.volume finish.inbox≤NativeSoftBodyPending.volume c.inbox+finish.donor.bill.released at bill
      omega
    · intro t j owns alive z raw
      rcases ok.covers t j owns alive z raw with old|waiting
      · exact .inl ((notices _ _).mpr (.inl old))
      · exact .inr waiting
  let f := ClosedPhysicalRoot.event ports handle key book.next
  have frontier := NativeSoftBodyFrontierTransaction.frontier addr owner home degree ready readyOK order body assigned cuts f rooted
  have actual := NativeSoftBodyFrontierTransaction.onFrontierFor addr owner home degree dispatch widths order q empty ordered
    body body narrow mono cuts handle key book ready readyOK frontier
  have sources := NativeSoftBodyDonorSources.matched (Quoted ports addr c.storage) owners headers groups s good.good previous i cap region test xs history
  have writes := NativeSoftBodyExpiryWrites.transact addr order owner home dispatch q body cuts handle key book ready
  refine ⟨transfer.1,transfer.2.1,actual.1,actual.2,?_⟩
  intro j x v stored
  exact NativeSoftBodyExpiryKeys.carried ports addr mono writes (sources j x v stored)

end UndirectedSSSP.NativeSoftBodyMatchedTransaction
