import NativeSoftBodyNotifications

/-! One indexed payment transaction. The passive step takes its actual
finite store as input and returns the new finite store. Exterior rows
and proposals are evaluated once, with every real receipt entered into
its destination body's retained notification list. -/
noncomputable section
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeSoftBodyTransaction
open scoped NNReal
open NativeCuts (Cut)
open ProxyCalendar (Fire)
open IndexedPassiveRetirement (Addressing Storage Cursor TicketOrder)
open NativeSoftBodyPending (Bank Good volume)
open ClosedPhysicalRoot (Ports Book)
open PhysicalBusiness (GraphRows Body)
open NativeSoftBodyNotifications (receive)
open OriginalOutput (Graph)
variable {T A V I : Type} [DecidableEq T] {G : Graph V ℝ≥0 I} {pt : T→V}
variable (addr : Addressing T n) (owner : Fin n→Option (Fin b))
variable {ports : Ports A T} {rows : GraphRows G pt}

structure Carry (n b : Nat) where
  storage : Storage n ℝ≥0
  inbox : Bank n b
  arrivals : Nat
  drained : Nat

def Valid (book : Book A T) (carry : Carry n b) : Prop :=
  carry.storage.view addr=book.physical.bank ∧ Good owner carry.inbox ∧
    volume carry.inbox+carry.drained≤carry.arrivals

def startup (book : Book A T) : Carry n b :=
  ⟨Storage.load addr book.physical.bank,NativeSoftBodyPending.empty n b,0,0⟩

omit [DecidableEq T] in
theorem startup_valid (book : Book A T) : Valid addr owner book (startup (b:=b) addr book) := by
  exact ⟨Storage.load_view ..,NativeSoftBodyPending.empty_good _,by simp [startup,volume,NativeSoftBodyPending.empty,Vector.get]⟩

def close (order : TicketOrder T) (rows : GraphRows G pt) (admit : T→ℝ≥0→Bool) (store : Storage n ℝ≥0) :=
  let gate := RawRetirement.InCut (⟨[],admit⟩ : RawRetirement.Event T ℝ≥0)
  (Cursor.run addr order gate rows.internal order.entries.size (Cursor.init addr order gate store)).store

theorem closed (order : TicketOrder T) (order_eq : order.entries.toList=rows.tickets) (admit : T→ℝ≥0→Bool) (store : Storage n ℝ≥0) :
    let gate := RawRetirement.InCut (⟨[],admit⟩ : RawRetirement.Event T ℝ≥0)
    (close addr order rows admit store).view addr=RawRetirement.run gate rows.internal rows.tickets rows.tickets.length (store.view addr) := by
  intro gate
  have exact_ := (Cursor.run_exact addr order gate rows.internal order.entries.size _
    (Cursor.init_valid addr order gate store)).1
  have size : order.entries.size=rows.tickets.length := by simpa using congrArg List.length order_eq
  exact (exact_.trans (by rw [order_eq,size];rfl))

structure Result (A T : Type) (n b : Nat) where
  book : Book A T
  offers : List (WindowExhaustion.Offer A)
  carry : Carry n b

variable (dispatch : IndexedNativeCalendar.Dispatch ports rows a r)
def take (body : Option (Fin b)) (s : Bank n b) := match body with
  | none => ([],s)
  | some j => NativeSoftBodyPending.take s j

theorem take_valid (body : Option (Fin b)) (s : Bank n b) (good : Good owner s) :
    Good owner (take body s).2 ∧ volume (take body s).2+(take body s).1.length=volume s := by
  cases body with
  | none => exact ⟨good,rfl⟩
  | some j => exact ⟨(NativeSoftBodyPending.taken _ s good j).1,NativeSoftBodyPending.take_work s j⟩

def journal (body : Option (Fin b)) (cuts : A→Cut ℝ) (handle : A) (z : ℝ)
    (book : Book A T) (s : Carry n b) (store : Storage n ℝ≥0) : Result A T n b × List T :=
  let f := ClosedPhysicalRoot.event ports handle z book.next
  let pending := take body s.inbox
  let snap := {book.physical with bank:=store.view addr}
  let res := receive addr owner dispatch handle z book.next snap (fun y => cuts (ports.destination y)) store pending.2
  let written := res.1.physical.2.map (ScalarExecution.Proposal.written f)
  let local_ := res.1.physical.2.filter (fun op => op.target.root==ports.root)
  (⟨⟨res.1.physical.1,book.next+1,(handle,f)::book.events,written++book.offers,(f,snap)::book.samples⟩,
    local_.map (fun op => ⟨ports.destination op.target,op.scalar,op.frontier.endpoint⟩),
    ⟨res.1.storage,res.2,s.arrivals+res.1.receipts.length,s.drained+pending.1.length⟩⟩,res.1.receipts)

def finish (body : Option (Fin b)) (cuts : A→Cut ℝ) (handle : A) (z : ℝ)
    (book : Book A T) (s : Carry n b) (store : Storage n ℝ≥0) : Result A T n b :=
  (journal addr owner dispatch body cuts handle z book s store).1

def transact (order : TicketOrder T) (body : Option (Fin b)) (cuts : A→Cut ℝ) (handle : A) (z : ℝ)
    (book : Book A T) (s : Carry n b) : Result A T n b :=
  let f := ClosedPhysicalRoot.event ports handle z book.next
  let store := close addr order rows (ClosedPhysicalRoot.gate ports cuts f) s.storage
  finish addr owner dispatch body cuts handle z book s store

theorem actual (order : TicketOrder T) (order_eq : order.entries.toList=rows.tickets) (body : Option (Fin b))
    (cuts : A→Cut ℝ) (handle : A) (z : ℝ) (book : Book A T) (s : Carry n b) (good : Valid addr owner book s) :
    let out := transact addr owner dispatch order body cuts handle z book s
    (out.book,out.offers)=ClosedPhysicalRoot.work ports rows cuts handle z book ∧ Valid addr owner out.book out.carry := by
  intro out
  let f := ClosedPhysicalRoot.event ports handle z book.next
  let gate := ClosedPhysicalRoot.gate ports cuts
  let pending := take body s.inbox
  let store := close addr order rows (gate f) s.storage
  let snap := {book.physical with bank:=store.view addr}
  let front := fun y => cuts (ports.destination y)
  let res := receive addr owner dispatch handle z book.next snap front store pending.2
  have snapshot : snap=rows.passive gate f book.physical := by
    have bank := closed (rows:=rows) addr order order_eq (gate f) s.storage
    dsimp only at bank
    rw [good.1] at bank
    exact congrArg (fun b => {book.physical with bank:=b}) bank
  have cleared := take_valid owner body s.inbox good.2.1
  have sent := NativePassiveDeltas.deliver_exact addr dispatch handle z book.next snap front store rfl
  have booked : res.1.physical=rows.deliver f front snap := sent.physical
  have receipt := NativeSoftBodyNotifications.delivered addr owner dispatch handle z book.next snap front store rfl pending.2 cleared.1
  refine ⟨?_,sent.valid,receipt.1,?_⟩
  · unfold out transact finish ClosedPhysicalRoot.work
    dsimp only
    change ((⟨res.1.physical.1,book.next+1,(handle,f)::book.events,(res.1.physical.2.map (ScalarExecution.Proposal.written f))++book.offers,(f,snap)::book.samples⟩ : Book A T),
      (res.1.physical.2.filter (fun op => op.target.root==ports.root)).map (fun op => (⟨ports.destination op.target,op.scalar,op.frontier.endpoint⟩ : WindowExhaustion.Offer A)))=_
    rw [booked,snapshot]
  · change volume res.2+(s.drained+pending.1.length)≤s.arrivals+res.1.receipts.length
    have used : volume pending.2+pending.1.length=volume s.inbox := cleared.2
    have bill : volume res.2≤volume pending.2+res.1.receipts.length := receipt.2.2.1
    have prior := good.2.2
    omega

end UndirectedSSSP.NativeSoftBodyTransaction
