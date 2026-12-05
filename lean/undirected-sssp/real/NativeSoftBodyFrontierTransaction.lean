import NativeSoftBodyFastRows
import NativeSoftBodyTransaction

/-! Execute the retained body's actual passive closure from a sparse frontier.
The next observation receives exterior arrivals through its generation inbox.
A separate generation holds unsettled prices that survived the last gate. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFrontierTransaction
open scoped NNReal
open ClosedPhysicalRoot (Book Ports)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open NativeCuts (Cut)
open IndexedPassiveRetirement (Addressing Storage TicketOrder)
open NativeSoftBodyPending (Bank Good)
open NativeSoftBodyTransaction (take)
open NativeSoftBodyNotifications (collect)
variable {T A V I : Type} [DecidableEq T] {G : Graph V ℝ≥0 I} {pt : T→V}
variable (addr : Addressing T n) (owner : Fin n → Option (Fin b))
variable {ports : Ports A T} {rows : GraphRows G pt}

structure Carry (n b : Nat) extends NativeSoftBodyTransaction.Carry n b where
  waiting : Bank n b
  revisits : Nat
  priorityWork : Nat
  priorityBudget : Nat
  pops : Nat
  rowWrites : Nat
  weightedPops : Nat

structure Valid (book : Book A T) (s : Carry n b) : Prop where
  base : NativeSoftBodyTransaction.Valid addr owner book s.toCarry
  waiting : Good owner s.waiting
  metered : s.priorityWork≤s.priorityBudget
  priority : s.priorityWork≤32*(s.drained+s.revisits+s.pops+s.rowWrites)+257*s.weightedPops
  covers : ∀t j,owner (addr.slot t)=some j → (s.storage.view addr).done t=none →
    ∀z,(s.storage.view addr).raw t=some z → addr.slot t∈s.inbox.pending.get j ∨ addr.slot t∈s.waiting.pending.get j

def start (book : Book A T) : Carry n b :=
  ⟨NativeSoftBodyTransaction.startup addr book,NativeSoftBodyPending.empty n b,0,0,0,0,0,0⟩

omit [DecidableEq T] in
theorem initial (book : Book A T) (empty : ∀t,book.physical.bank.raw t=none) :
    Valid addr owner book (start (b:=b) addr book) := by
  have base := NativeSoftBodyTransaction.startup_valid addr owner book
  refine ⟨base,NativeSoftBodyPending.empty_good _,le_rfl,by simp [start,NativeSoftBodyTransaction.startup],?_⟩
  intro t j belongs alive z price
  change ((NativeSoftBodyTransaction.startup (b:=b) addr book).storage.view addr).raw t=some z at price
  rw [base.1,empty] at price
  contradiction

def changed (s : Carry n b) (body : Option (Fin b)) :=
  ((take body s.inbox).1++(take body s.waiting).1).map addr.decode

def Scope (order : TicketOrder T) (body : Option (Fin b)) :=
  ∀t∈order.entries.toList,∃ j,body=some j ∧ owner (addr.slot t)=some j

omit [DecidableEq T] in
private theorem inside (s : Carry n b) (body : Option (Fin b)) (t : T) (j : Fin b) (here : body=some j)
    (found : addr.slot t∈s.inbox.pending.get j ∨ addr.slot t∈s.waiting.pending.get j) : t∈changed addr s body := by
  subst body
  exact List.mem_map.mpr ⟨addr.slot t,List.mem_append.mpr found,addr.decode_slot t⟩

omit [DecidableEq T] in
private theorem frontier (s : Carry n b) {book : Book A T} (good : Valid addr owner book s)
    (order : TicketOrder T) (body : Option (Fin b)) (assigned : Scope addr owner order body) :
    NativeSoftBodyFrontier.Frontier addr order s.storage (changed addr s body) := by
  intro t listed alive z price
  obtain ⟨j,here,owns⟩ := assigned t listed
  exact inside addr s body t j here (good.covers t j owns alive z price)

private theorem kept (bank : Bank n b) (good : Good owner bank) (body : Option (Fin b))
    (j : Fin b) (away : body≠some j) (t : Fin n) (seen : t∈bank.pending.get j) :
    t∈(take body bank).2.pending.get j := by
  cases body with
  | none => exact seen
  | some i => exact ((NativeSoftBodyPending.taken owner bank good i).2 t j).mpr ⟨fun eq => away (congrArg some eq.symm),seen⟩

def live (store : Storage n ℝ≥0) (t : T) := (store.raw.get (addr.slot t)).isSome && (store.done.get (addr.slot t)).isNone

omit [DecidableEq T] in
private theorem alive {store : Storage n ℝ≥0} {t : T} {z : ℝ≥0}
    (done : (store.view addr).done t=none) (raw : (store.view addr).raw t=some z) : live addr store t=true := by
  change store.done.get (addr.slot t)=none at done
  change store.raw.get (addr.slot t)=some z at raw
  simp [live,done,raw]

structure Result (A T : Type) (n b : Nat) where
  book : Book A T
  offers : List (WindowExhaustion.Offer A)
  carry : Carry n b

variable (dispatch : IndexedNativeCalendar.Dispatch ports rows a r)

def transact (order : TicketOrder T) (q : NativeSoftBodyReadyHeap.Heap order) (body : Option (Fin b)) (cuts : A→Cut ℝ)
    (handle : A) (z : ℝ) (book : Book A T) (s : Carry n b) : Result A T n b :=
  let f := ClosedPhysicalRoot.event ports handle z book.next
  let gate := RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts f⟩ : RawRetirement.Event T ℝ≥0)
  let xs := changed addr s body
  let settled := NativeSoftBodyHeapClosure.close addr order gate q rows.internal s.storage xs
  let store := settled.store
  let old := take body s.waiting
  let wait := collect addr owner (settled.touched.filter (live addr store)) old.2
  let out := NativeSoftBodyTransaction.finish addr owner dispatch body cuts handle z book s.toCarry store
  let budget := 31*settled.meter.positions+257*(order.entries.size.log2+1)*settled.meter.rebuilds+
    xs.length+settled.pops+settled.writes
  ⟨out.book,out.offers,⟨out.carry,wait,s.revisits+old.1.length,s.priorityWork+settled.meter.work,
    s.priorityBudget+budget,s.pops+settled.pops,s.rowWrites+settled.writes,s.weightedPops+(order.entries.size.log2+1)*settled.pops⟩⟩

theorem actual (order : TicketOrder T) (q : NativeSoftBodyReadyHeap.Heap order) (empty : NativeSoftBodyHeapClosure.Empty order q)
    (ordered : order.entries.toList=rows.tickets) (body : Option (Fin b))
    (assigned : Scope addr owner order body) (narrow : ∀t,(order.positions t).length≤1)
    (mono : ∀t,Monotone (ports.adjust t)) (cuts : A→Cut ℝ) (handle : A) (z : ℝ) (book : Book A T)
    (s : Carry n b) (good : Valid addr owner book s) :
    let out := transact addr owner dispatch order q body cuts handle z book s
    (out.book,out.offers)=ClosedPhysicalRoot.work ports rows cuts handle z book ∧ Valid addr owner out.book out.carry := by
  let f := ClosedPhysicalRoot.event ports handle z book.next
  let gate := RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts f⟩ : RawRetirement.Event T ℝ≥0)
  let settled := NativeSoftBodyHeapClosure.close addr order gate q rows.internal s.storage (changed addr s body)
  let store := settled.store
  have dense := NativeSoftBodyFrontier.actual addr order gate rows.internal s.storage (changed addr s body)
    (frontier addr owner s good order body assigned)
  have matched := NativeSoftBodyHeapClosure.actual addr order gate q empty rows.internal s.storage (changed addr s body)
    (frontier addr owner s good order body assigned)
  have same : store=(NativeSoftBodyFrontier.run addr order gate rows.internal s.storage (changed addr s body)).cursor.store := matched.1
  have store_eq : store=NativeSoftBodyTransaction.close addr order rows (ClosedPhysicalRoot.gate ports cuts f) s.storage :=
    same.trans (congrArg (·.store) dense.1)
  let out := NativeSoftBodyTransaction.finish addr owner dispatch body cuts handle z book s.toCarry store
  have eq : out=NativeSoftBodyTransaction.transact addr owner dispatch order body cuts handle z book s.toCarry := by
    unfold out
    rw [store_eq]
    rfl
  have base := NativeSoftBodyTransaction.actual addr owner dispatch order ordered body cuts handle z book s.toCarry good.base
  rw [←eq] at base
  let blocked := take body s.waiting
  let wait := collect addr owner (settled.touched.filter (live addr store)) blocked.2
  have save := NativeSoftBodyNotifications.collected addr owner (settled.touched.filter (live addr store)) blocked.2
    (NativeSoftBodyTransaction.take_valid owner body s.waiting good.waiting).1
  have debit := matched.2.2
  change settled.meter.work+HeapDeleteCost.workPotential settled.meter.heap.forest+31*0+257*(order.entries.size.log2+1)*0≤
    0+HeapDeleteCost.workPotential q.forest+31*settled.meter.positions+257*(order.entries.size.log2+1)*settled.meter.rebuilds+
    ((changed addr s body).length+settled.pops+settled.writes) at debit
  rw [NativeSoftBodyHeapClosure.empty_credit order q empty] at debit
  have oldBill := good.metered
  refine ⟨base.1,base.2,save.1,?_,?_,?_⟩
  · change s.priorityWork+settled.meter.work≤s.priorityBudget+(31*settled.meter.positions+
      257*(order.entries.size.log2+1)*settled.meter.rebuilds+(changed addr s body).length+settled.pops+settled.writes)
    omega
  · have localFee := NativeSoftBodyFastRows.work addr order gate (NativeSoftBodyFastRows.gate_down ports cuts f mono) narrow
      q empty rows.internal s.storage (changed addr s body) (frontier addr owner s good order body assigned)
    let tickets := (take body s.inbox).1
    let waiting := (take body s.waiting).1
    have width : (changed addr s body).length=tickets.length+waiting.length := by simp [changed,tickets,waiting]
    change settled.meter.work≤32*((changed addr s body).length+settled.pops+settled.writes)+257*(order.entries.size.log2+1)*settled.pops at localFee
    rw [width,Nat.mul_assoc] at localFee
    change s.priorityWork+settled.meter.work≤32*(s.drained+tickets.length+(s.revisits+waiting.length)+(s.pops+settled.pops)+(s.rowWrites+settled.writes))+
      257*(s.weightedPops+(order.entries.size.log2+1)*settled.pops)
    have prior := good.priority
    omega
  intro t j owns done p written
  let prior := take body s.inbox
  let snap := {book.physical with bank:=store.view addr}
  let front := fun y => cuts (ports.destination y)
  let batch := NativeSoftBodyNotifications.receive addr owner dispatch handle z book.next snap front store prior.2
  have sent := NativePassiveDeltas.deliver_exact addr dispatch handle z book.next snap front store rfl
  have added := NativeSoftBodyNotifications.collected addr owner batch.1.receipts prior.2
    (NativeSoftBodyTransaction.take_valid owner body s.inbox good.base.2.1).1
  change addr.slot t∈batch.2.pending.get j ∨ addr.slot t∈wait.pending.get j
  by_cases extReceipt : t∈batch.1.receipts
  · exact .inl ((added.2.2 _ j).mpr (.inr ⟨⟨t,extReceipt,rfl⟩,owns⟩))
  · have sync : batch.1.storage.view addr=batch.1.physical.1.bank := sent.valid
    change (batch.1.storage.view addr).done t=none at done
    change (batch.1.storage.view addr).raw t=some p at written
    rw [sync] at done written
    have paid : (store.view addr).raw t=some p := (sent.raw t extReceipt).symm.trans written
    have pending : (store.view addr).done t=none := (congrFun sent.done t).symm.trans done
    by_cases internal : t∈settled.touched
    · exact .inr ((save.2.2 _ j).mpr (.inr ⟨⟨t,List.mem_filter.mpr ⟨internal,alive addr pending paid⟩,rfl⟩,owns⟩))
    · have absent := fun seen => internal (matched.2.1.symm ▸ seen)
      obtain ⟨miss,raw,unpaid⟩ := dense.2 t absent
      rw [same] at pending paid
      have old := good.covers t j owns (unpaid.symm.trans pending) p (raw.symm.trans paid)
      have away : body≠some j := fun here => miss (inside addr s body t j here old)
      rcases old with ext|waited
      · exact .inl ((added.2.2 _ j).mpr (.inl (kept owner s.inbox good.base.2.1 body j away _ ext)))
      · exact .inr ((save.2.2 _ j).mpr (.inl (kept owner s.waiting good.waiting body j away _ waited)))

end UndirectedSSSP.NativeSoftBodyFrontierTransaction
