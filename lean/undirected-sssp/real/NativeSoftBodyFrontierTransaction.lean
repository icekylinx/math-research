import NativeSoftBodyWakeBank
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
variable (home : Fin n→Nat)
variable {ports : Ports A T} {rows : GraphRows G pt}

structure Carry (n b : Nat) extends NativeSoftBodyTransaction.Carry n b where
  waiting : NativeSoftBodyWakeBank.Page n b
  revisits : Nat
  priorityWork : Nat
  priorityBudget : Nat
  pops : Nat
  rowWrites : Nat
  weightedPops : Nat

structure Valid (book : Book A T) (s : Carry n b) : Prop where
  base : NativeSoftBodyTransaction.Valid addr owner book s.toCarry
  waiting : NativeSoftBodyWakeBank.Good owner home s.waiting
  metered : s.priorityWork≤s.priorityBudget
  priority : s.priorityWork≤32*(s.drained+s.revisits+s.pops+s.rowWrites)+257*s.weightedPops
  covers : ∀t j,owner (addr.slot t)=some j → (s.storage.view addr).done t=none →
    ∀z,(s.storage.view addr).raw t=some z → addr.slot t∈s.inbox.pending.get j ∨ addr.slot t∈s.waiting.bank.pending.get j

def start (book : Book A T) : Carry n b :=
  ⟨NativeSoftBodyTransaction.startup addr book,NativeSoftBodyWakeBank.blank n b,0,0,0,0,0,0⟩

omit [DecidableEq T] in
theorem initial (book : Book A T) (empty : ∀t,book.physical.bank.raw t=none) :
    Valid addr owner home book (start (b:=b) addr book) := by
  have base := NativeSoftBodyTransaction.startup_valid addr owner book
  refine ⟨base,NativeSoftBodyWakeBank.empty_good _ _,le_rfl,by simp [start,NativeSoftBodyTransaction.startup],?_⟩
  intro t j belongs alive z price
  change ((NativeSoftBodyTransaction.startup (b:=b) addr book).storage.view addr).raw t=some z at price
  rw [base.1,empty] at price
  contradiction

def changed (s : Carry n b) (root : Nat) (body : Option (Fin b)) :=
  let active := NativeSoftBodyWakeBank.select s.waiting root body
  ((take body s.inbox).1++(NativeSoftBodyWakeBank.take active s.waiting).1).map addr.decode

def Scope (order : TicketOrder T) (body : Option (Fin b)) :=
  ∀t∈order.entries.toList,∃ j,body=some j ∧ owner (addr.slot t)=some j

omit [DecidableEq T] in
private theorem notified (s : Carry n b) (root : Nat) (body : Option (Fin b)) (t : T) (j : Fin b)
    (here : body=some j) (found : addr.slot t∈s.inbox.pending.get j) : t∈changed addr s root body := by
  subst body
  exact List.mem_map.mpr ⟨addr.slot t,List.mem_append_left _ found,addr.decode_slot t⟩

omit [DecidableEq T] in
private theorem woken (s : Carry n b) (root : Nat) (body : Option (Fin b)) (t : T) (j : Fin b)
    (here : NativeSoftBodyWakeBank.select s.waiting root body=some j)
    (found : addr.slot t∈s.waiting.bank.pending.get j) : t∈changed addr s root body := by
  unfold changed
  rw [here]
  exact List.mem_map.mpr ⟨addr.slot t,List.mem_append_right _ found,addr.decode_slot t⟩

omit [DecidableEq T] in
theorem frontier (s : Carry n b) {book : Book A T} (good : Valid addr owner home book s)
    (order : TicketOrder T) (body : Option (Fin b)) (assigned : Scope addr owner order body)
    (cuts : A→Cut ℝ) (f : ProxyCalendar.Fire) (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t) :
    NativeSoftBodyFrontier.ReadyFrontier addr order
      (RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts f⟩ : RawRetirement.Event T ℝ≥0))
      s.storage (changed addr s ports.root body) := by
  intro t listed z eligible
  obtain ⟨alive,written,admitted⟩ := RawRetirement.eligible_some.mp eligible
  obtain ⟨j,here,owns⟩ := assigned t listed
  rcases good.covers t j owns alive z written with fresh | waiting
  · exact notified addr s _ body t j here fresh
  · change ClosedPhysicalRoot.gate ports cuts f t z=true at admitted
    classical
    unfold ClosedPhysicalRoot.gate at admitted
    have rank : home (addr.slot t)≤ports.root := (rooted t).trans
      ((of_decide_eq_true admitted).elim Nat.le_of_lt (fun h => h.1.le))
    subst body
    exact woken addr s _ _ t j ((NativeSoftBodyWakeBank.selection owner home s.waiting good.waiting _ j).mpr
      ⟨addr.slot t,waiting,rank⟩) waiting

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
  let xs := changed addr s ports.root body
  let settled := NativeSoftBodyHeapClosure.close addr order gate q rows.internal s.storage xs
  let store := settled.store
  let old := NativeSoftBodyWakeBank.take (NativeSoftBodyWakeBank.select s.waiting ports.root body) s.waiting
  let wait := NativeSoftBodyWakeBank.collect owner home addr (settled.touched.filter (live addr store)) old.2
  let out := NativeSoftBodyTransaction.finish addr owner dispatch body cuts handle z book s.toCarry store
  let budget := 31*settled.meter.positions+257*(order.entries.size.log2+1)*settled.meter.rebuilds+
    xs.length+settled.pops+settled.writes
  ⟨out.book,out.offers,⟨out.carry,wait,s.revisits+old.1.length,s.priorityWork+settled.meter.work,
    s.priorityBudget+budget,s.pops+settled.pops,s.rowWrites+settled.writes,s.weightedPops+(order.entries.size.log2+1)*settled.pops⟩⟩

theorem actual (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t) (order : TicketOrder T) (q : NativeSoftBodyReadyHeap.Heap order) (empty : NativeSoftBodyHeapClosure.Empty order q)
    (ordered : order.entries.toList=rows.tickets) (body : Option (Fin b))
    (assigned : Scope addr owner order body) (narrow : ∀t,(order.positions t).length≤1)
    (mono : ∀t,Monotone (ports.adjust t)) (cuts : A→Cut ℝ) (handle : A) (z : ℝ) (book : Book A T)
    (s : Carry n b) (good : Valid addr owner home book s) :
    let out := transact addr owner home dispatch order q body cuts handle z book s
    (out.book,out.offers)=ClosedPhysicalRoot.work ports rows cuts handle z book ∧ Valid addr owner home out.book out.carry := by
  let f := ClosedPhysicalRoot.event ports handle z book.next
  let gate := RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts f⟩ : RawRetirement.Event T ℝ≥0)
  let settled := NativeSoftBodyHeapClosure.close addr order gate q rows.internal s.storage (changed addr s ports.root body)
  let store := settled.store
  have dense := NativeSoftBodyFrontier.actual_ready addr order gate rows.internal s.storage (changed addr s ports.root body)
    (frontier addr owner home s good order body assigned cuts f rooted)
  have matched := NativeSoftBodyHeapClosure.actual_ready addr order gate q empty rows.internal s.storage (changed addr s ports.root body)
    (frontier addr owner home s good order body assigned cuts f rooted)
  have same : store=(NativeSoftBodyFrontier.run addr order gate rows.internal s.storage (changed addr s ports.root body)).cursor.store := matched.1
  have store_eq : store=NativeSoftBodyTransaction.close addr order rows (ClosedPhysicalRoot.gate ports cuts f) s.storage :=
    same.trans (congrArg (·.store) dense.1)
  let out := NativeSoftBodyTransaction.finish addr owner dispatch body cuts handle z book s.toCarry store
  have eq : out=NativeSoftBodyTransaction.transact addr owner dispatch order body cuts handle z book s.toCarry := by
    unfold out
    rw [store_eq]
    rfl
  have base := NativeSoftBodyTransaction.actual addr owner dispatch order ordered body cuts handle z book s.toCarry good.base
  rw [←eq] at base
  let blocked := NativeSoftBodyWakeBank.take (NativeSoftBodyWakeBank.select s.waiting ports.root body) s.waiting
  let wait := NativeSoftBodyWakeBank.collect owner home addr (settled.touched.filter (live addr store)) blocked.2
  have dormant := NativeSoftBodyWakeBank.taken owner home s.waiting good.waiting (NativeSoftBodyWakeBank.select s.waiting ports.root body)
  have save := NativeSoftBodyWakeBank.collected owner home addr (settled.touched.filter (live addr store)) blocked.2 dormant.1
  have debit := matched.2.2
  change settled.meter.work+HeapDeleteCost.workPotential settled.meter.heap.forest+31*0+257*(order.entries.size.log2+1)*0≤
    0+HeapDeleteCost.workPotential q.forest+31*settled.meter.positions+257*(order.entries.size.log2+1)*settled.meter.rebuilds+
    ((changed addr s ports.root body).length+settled.pops+settled.writes) at debit
  rw [NativeSoftBodyHeapClosure.empty_credit order q empty] at debit
  have oldBill := good.metered
  refine ⟨base.1,base.2,save.1,?_,?_,?_⟩
  · change s.priorityWork+settled.meter.work≤s.priorityBudget+(31*settled.meter.positions+
      257*(order.entries.size.log2+1)*settled.meter.rebuilds+(changed addr s ports.root body).length+settled.pops+settled.writes)
    omega
  · have localFee := NativeSoftBodyFastRows.work_ready addr order gate (NativeSoftBodyFastRows.gate_down ports cuts f mono) narrow
      q empty rows.internal s.storage (changed addr s ports.root body) (frontier addr owner home s good order body assigned cuts f rooted)
    let tickets := (take body s.inbox).1
    let waiting := blocked.1
    have width : (changed addr s ports.root body).length=tickets.length+waiting.length := by simp [changed,tickets,waiting,blocked]
    change settled.meter.work≤32*((changed addr s ports.root body).length+settled.pops+settled.writes)+257*(order.entries.size.log2+1)*settled.pops at localFee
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
  change addr.slot t∈batch.2.pending.get j ∨ addr.slot t∈wait.bank.pending.get j
  by_cases extReceipt : t∈batch.1.receipts
  · exact .inl ((added.2.2 _ j).mpr (.inr ⟨⟨t,extReceipt,rfl⟩,owns⟩))
  · have sync : batch.1.storage.view addr=batch.1.physical.1.bank := sent.valid
    change (batch.1.storage.view addr).done t=none at done
    change (batch.1.storage.view addr).raw t=some p at written
    rw [sync] at done written
    have paid : (store.view addr).raw t=some p := (sent.raw t extReceipt).symm.trans written
    have pending : (store.view addr).done t=none := (congrFun sent.done t).symm.trans done
    by_cases internal : t∈settled.touched
    · exact .inr ((save.2 _ j).mpr (.inr ⟨⟨t,List.mem_filter.mpr ⟨internal,alive addr pending paid⟩,rfl⟩,owns⟩))
    · have absent := fun seen => internal (matched.2.1.symm ▸ seen)
      obtain ⟨miss,raw,unpaid⟩ := dense.2 t absent
      rw [same] at pending paid
      have old := good.covers t j owns (unpaid.symm.trans pending) p (raw.symm.trans paid)
      rcases old with ext|waited
      · have away : body≠some j := fun here => miss (notified addr s _ body t j here ext)
        exact .inl ((added.2.2 _ j).mpr (.inl (kept owner s.inbox good.base.2.1 body j away _ ext)))
      · have away : NativeSoftBodyWakeBank.select s.waiting ports.root body≠some j :=
          fun selected => miss (woken addr s _ body t j selected waited)
        exact .inr ((save.2 _ j).mpr (.inl ((dormant.2 _ j).mpr ⟨away,waited⟩)))

end UndirectedSSSP.NativeSoftBodyFrontierTransaction
