import NativeSoftBodySplitMass
import NativeSoftBodyTransaction
import NativeSoftBodyWarmArchive

/-! Execute the retained body's actual passive closure from a sparse frontier.
The next observation receives exterior arrivals through its generation inbox.
Survivors assigned to a future root stay in their own indexed generation. -/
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
variable (home : Fin n→Nat) (degree : T→Nat)
variable {ports : Ports A T} {rows : GraphRows G pt}

structure Carry (n b : Nat) extends NativeSoftBodyTransaction.Carry n b where
  waiting : NativeSoftBodySplitWake.Page n b
  revisits : Nat
  largeRevisits : Nat
  probeChecks : Nat
  hookCredits : Nat
  priorityWork : Nat
  priorityBudget : Nat
  pops : Nat
  rowWrites : Nat
  weightedPops : Nat
  warm : NativeSoftBodyWarmArchive.Archive
  futureRevisits : Nat

structure Valid (book : Book A T) (s : Carry n b) : Prop where
  base : NativeSoftBodyTransaction.Valid addr owner book s.toCarry
  waiting : NativeSoftBodySplitWake.Good owner home s.waiting
  metered : s.priorityWork≤s.priorityBudget
  priority : s.priorityWork≤32*(s.drained+s.revisits+s.pops+s.rowWrites)+257*s.weightedPops
  smallPaid : s.revisits≤s.largeRevisits+s.weightedPops
  probesPaid : s.probeChecks≤s.hookCredits
  hookBound : s.hookCredits≤book.next*(n.log2+1)
  popBound : s.weightedPops≤(n.log2+1)*s.pops
  warm : NativeSoftBodyWarmArchive.Valid s.warm
  revisitBound : s.largeRevisits≤book.next*n
  popStock : s.pops≤NativeSoftBodyHeapClosure.stock addr (fun _ => 1) book.physical.bank.done
  rowStock : s.rowWrites≤NativeSoftBodyHeapClosure.stock addr degree book.physical.bank.done
  covers : ∀t j,owner (addr.slot t)=some j → (s.storage.view addr).done t=none →
    ∀z,(s.storage.view addr).raw t=some z → addr.slot t∈s.inbox.pending.get j ∨ NativeSoftBodySplitWake.Member s.waiting (addr.slot t) j

def start (book : Book A T) : Carry n b :=
  ⟨NativeSoftBodyTransaction.startup addr book,NativeSoftBodySplitWake.blank n b,0,0,0,0,0,0,0,0,0,NativeSoftBodyWarmArchive.empty,0⟩

omit [DecidableEq T] in
theorem initial (book : Book A T) (empty : ∀t,book.physical.bank.raw t=none) :
    Valid addr owner home degree book (start (b:=b) addr book) := by
  have base := NativeSoftBodyTransaction.startup_valid addr owner book
  refine ⟨base,NativeSoftBodySplitWake.initial _ _,le_rfl,by simp [start,NativeSoftBodyTransaction.startup],le_rfl,le_rfl,Nat.zero_le _,by simp [start],NativeSoftBodyWarmArchive.initial,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,?_⟩
  intro t j belongs alive z price
  change ((NativeSoftBodyTransaction.startup (b:=b) addr book).storage.view addr).raw t=some z at price
  rw [base.1,empty] at price
  contradiction

def retain (s : Carry n b) (p : NativeSoftBodyWarmProgram.Page room) : Carry n b :=
  {s with warm:=NativeSoftBodyWarmArchive.retain s.warm p}

omit [DecidableEq T] in
theorem retained (s : Carry n b) {book : Book A T} (ready : Valid addr owner home degree book s)
    (p : NativeSoftBodyWarmProgram.Page room) (good : NativeSoftBodyWarmProgram.Good p)
    (hist : NativeSoftBodyWarmProgram.Logged p) : Valid addr owner home degree book (retain s p) :=
  {ready with warm:=NativeSoftBodyWarmArchive.retained _ ready.warm p good hist}

def changed (s : Carry n b) (active : NativeSoftBodySplitProbe.Choice b) (body : Option (Fin b)) :=
  ((take body s.inbox).1++(NativeSoftBodySplitProbe.take active s.waiting).1).map addr.decode

def Scope (order : TicketOrder T) (body : Option (Fin b)) :=
  ∀t∈order.entries.toList,∃ j,body=some j ∧ owner (addr.slot t)=some j

omit [DecidableEq T] in
theorem capacity (addr : Addressing T n) (order : TicketOrder T) (narrow : ∀t,(order.positions t).length≤1) : order.entries.size≤n := by
  let f (i : Fin order.entries.size) := addr.slot order.entries[i]
  have unique : Function.Injective f := by
    intro i j eq
    have same := addr.slot_injective eq
    have a := (order.positions_exact order.entries[i] i.val).mpr (Array.getElem?_eq_getElem i.isLt)
    have b := (order.positions_exact order.entries[i] j.val).mpr ((Array.getElem?_eq_getElem j.isLt).trans (congrArg some same.symm))
    have singleton (xs : List Nat) (hi : i.val∈xs) (hj : j.val∈xs) (bound : xs.length≤1) : i.val=j.val := by
      cases xs with
      | nil => contradiction
      | cons head tail =>
        cases tail with
        | nil => simp only [List.mem_singleton] at hi hj; exact hi.trans hj.symm
        | cons x xs => simp at bound
    exact Fin.ext (singleton _ a b (narrow _))
  simpa using Fintype.card_le_of_injective f unique

private theorem log_le {x y : Nat} (xy : x≤y) : x.log2≤y.log2 := by
  rcases Nat.eq_zero_or_pos x with rfl|positive
  · simp
  · exact (Nat.le_log2 (positive.trans_le xy).ne').mpr ((Nat.log2_self_le positive.ne').trans xy)

omit [DecidableEq T] in
private theorem notified (s : Carry n b) (active : NativeSoftBodySplitProbe.Choice b) (body : Option (Fin b)) (t : T) (j : Fin b)
    (here : body=some j) (found : addr.slot t∈s.inbox.pending.get j) : t∈changed addr s active body := by
  subst body
  exact List.mem_map.mpr ⟨addr.slot t,List.mem_append_left _ found,addr.decode_slot t⟩

omit [DecidableEq T] in
private theorem woken (s : Carry n b) (active : NativeSoftBodySplitProbe.Choice b) (body : Option (Fin b)) (t : T)
    (released : addr.slot t∈(NativeSoftBodySplitProbe.take active s.waiting).1) : t∈changed addr s active body :=
  List.mem_map.mpr ⟨addr.slot t,List.mem_append_right _ released,addr.decode_slot t⟩

omit [DecidableEq T] in
theorem frontier (s : Carry n b) {book : Book A T} (good : Valid addr owner home degree book s)
    (order : TicketOrder T) (body : Option (Fin b)) (assigned : Scope addr owner order body)
    (cuts : A→Cut ℝ) (f : ProxyCalendar.Fire) (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t) :
    let gate := RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts f⟩ : RawRetirement.Event T ℝ≥0)
    let ready := NativeSoftBodySurvivorReplay.ready addr order gate s.storage
    let active := (NativeSoftBodySplitProbe.check s.waiting ports.root body ready (order.entries.size.log2+1)).active
    NativeSoftBodyFrontier.ReadyFrontier addr order gate s.storage (changed addr s active body) := by
  intro gate ready active t listed z eligible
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
    have paid : ready (addr.slot t)=true := (NativeSoftBodySurvivorReplay.ready_iff addr order gate s.storage _).mpr
      (by rw [addr.decode_slot]; exact ⟨listed,z,eligible⟩)
    exact woken addr s _ _ t (NativeSoftBodySplitProbe.present owner home s.waiting good.waiting ports.root j ready _
      (addr.slot t) waiting rank paid)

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

structure Detailed (A T : Type) (n b : Nat) extends Result A T n b where
  touched : List T
  receipts : List T

def transactFor (order : TicketOrder T) (q : NativeSoftBodyReadyHeap.Heap order) (body wake : Option (Fin b)) (cuts : A→Cut ℝ)
    (handle : A) (z : ℝ) (book : Book A T) (s : Carry n b) : Detailed A T n b :=
  let f := ClosedPhysicalRoot.event ports handle z book.next
  let gate := RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts f⟩ : RawRetirement.Event T ℝ≥0)
  let ready := NativeSoftBodySurvivorReplay.ready addr order gate s.storage
  let poll := NativeSoftBodySplitProbe.check s.waiting ports.root wake ready (order.entries.size.log2+1)
  let active := poll.active
  let xs := changed addr s active body
  let settled := NativeSoftBodyHeapClosure.close addr order gate q rows.internal s.storage xs
  let store := settled.store
  let old := NativeSoftBodySplitProbe.take active s.waiting
  let wait := NativeSoftBodySplitWake.collect owner home ports.root addr (settled.touched.filter (live addr store)) old.2
  let transfer := NativeSoftBodyTransaction.journal addr owner dispatch body cuts handle z book s.toCarry store
  let out := transfer.1
  let budget := 31*settled.meter.positions+257*(order.entries.size.log2+1)*settled.meter.rebuilds+
    xs.length+settled.pops+settled.writes
  let count := old.1.length
  let large := if order.entries.size.log2+1<count then count else 0
  ⟨⟨out.book,out.offers,⟨out.carry,wait,s.revisits+count,s.largeRevisits+large,
    s.probeChecks+poll.tests,s.hookCredits+(order.entries.size.log2+1),s.priorityWork+settled.meter.work,
    s.priorityBudget+budget,s.pops+settled.pops,s.rowWrites+settled.writes,s.weightedPops+(order.entries.size.log2+1)*settled.pops,s.warm,
    s.futureRevisits+(NativeSoftBodyWakeBank.take active.2 s.waiting.future).1.length⟩⟩,settled.touched,transfer.2⟩

def transact (order : TicketOrder T) (q : NativeSoftBodyReadyHeap.Heap order) (body : Option (Fin b)) (cuts : A→Cut ℝ)
    (handle : A) (z : ℝ) (book : Book A T) (s : Carry n b) : Result A T n b :=
  (transactFor addr owner home dispatch order q body body cuts handle z book s).toResult

def futureMass (owner : Fin n→Option (Fin b)) (root : Nat) (s : Carry n b) :=
  s.futureRevisits+(NativeSoftBodySplitMass.stock owner root s.waiting).card

theorem future_step (order : TicketOrder T) (q : NativeSoftBodyReadyHeap.Heap order) (body : Option (Fin b))
    (cuts : A→Cut ℝ) (handle : A) (z : ℝ) (book : Book A T) (s : Carry n b)
    (ok : NativeSoftBodySplitWake.Good owner home s.waiting) :
    futureMass owner ports.root (transact addr owner home dispatch order q body cuts handle z book s).carry≤
      futureMass owner ports.root s := by
  let f := ClosedPhysicalRoot.event ports handle z book.next
  let gate := RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts f⟩ : RawRetirement.Event T ℝ≥0)
  let ready := NativeSoftBodySurvivorReplay.ready addr order gate s.storage
  let depth := order.entries.size.log2+1
  let active := (NativeSoftBodySplitProbe.check s.waiting ports.root body ready depth).active
  let closure := NativeSoftBodyHeapClosure.close addr order gate q rows.internal s.storage (changed addr s active body)
  let xs := closure.touched.filter (live addr closure.store)
  let next := NativeSoftBodySplitWake.collect owner home ports.root addr xs (NativeSoftBodySplitProbe.take active s.waiting).2
  let consumed := (NativeSoftBodyWakeBank.take active.2 s.waiting.future).1.length
  have debit := NativeSoftBodySplitMass.paid owner home s.waiting ok ports.root body ready depth addr xs
  change consumed+(NativeSoftBodySplitMass.stock owner ports.root next).card≤(NativeSoftBodySplitMass.stock owner ports.root s.waiting).card at debit
  change s.futureRevisits+consumed+(NativeSoftBodySplitMass.stock owner ports.root next).card≤
    s.futureRevisits+(NativeSoftBodySplitMass.stock owner ports.root s.waiting).card
  omega

theorem onFrontierFor (widths : ∀t,degree t=(rows.internal t).length) (order : TicketOrder T) (q : NativeSoftBodyReadyHeap.Heap order) (empty : NativeSoftBodyHeapClosure.Empty order q)
    (ordered : order.entries.toList=rows.tickets) (body wake : Option (Fin b))
    (narrow : ∀t,(order.positions t).length≤1)
    (mono : ∀t,Monotone (ports.adjust t)) (cuts : A→Cut ℝ) (handle : A) (z : ℝ) (book : Book A T)
    (s : Carry n b) (good : Valid addr owner home degree book s)
    (found : let fire := ClosedPhysicalRoot.event ports handle z book.next
      let gate := RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts fire⟩ : RawRetirement.Event T ℝ≥0)
      let active := (NativeSoftBodySplitProbe.check s.waiting ports.root wake (NativeSoftBodySurvivorReplay.ready addr order gate s.storage) (order.entries.size.log2+1)).active
      NativeSoftBodyFrontier.ReadyFrontier addr order gate s.storage (changed addr s active body)) :
    let out := transactFor addr owner home dispatch order q body wake cuts handle z book s
    (out.book,out.offers)=ClosedPhysicalRoot.work ports rows cuts handle z book ∧ Valid addr owner home degree out.book out.carry := by
  let f := ClosedPhysicalRoot.event ports handle z book.next
  let gate := RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts f⟩ : RawRetirement.Event T ℝ≥0)
  let ready := NativeSoftBodySurvivorReplay.ready addr order gate s.storage
  let active := (NativeSoftBodySplitProbe.check s.waiting ports.root wake ready (order.entries.size.log2+1)).active
  let settled := NativeSoftBodyHeapClosure.close addr order gate q rows.internal s.storage (changed addr s active body)
  let store := settled.store
  have dense := NativeSoftBodyFrontier.actual_ready addr order gate rows.internal s.storage (changed addr s active body)
    found
  have matched := NativeSoftBodyHeapClosure.actual_ready addr order gate q empty rows.internal s.storage (changed addr s active body)
    found
  have same : store=(NativeSoftBodyFrontier.run addr order gate rows.internal s.storage (changed addr s active body)).cursor.store := matched.1
  have store_eq : store=NativeSoftBodyTransaction.close addr order rows (ClosedPhysicalRoot.gate ports cuts f) s.storage :=
    same.trans (congrArg (·.store) dense.1)
  let out := NativeSoftBodyTransaction.finish addr owner dispatch body cuts handle z book s.toCarry store
  have eq : out=NativeSoftBodyTransaction.transact addr owner dispatch order body cuts handle z book s.toCarry := by
    unfold out
    rw [store_eq]
    rfl
  have base := NativeSoftBodyTransaction.actual addr owner dispatch order ordered body cuts handle z book s.toCarry good.base
  rw [←eq] at base
  let blocked := NativeSoftBodySplitProbe.take active s.waiting
  let wait := NativeSoftBodySplitWake.collect owner home ports.root addr (settled.touched.filter (live addr store)) blocked.2
  have dormant := NativeSoftBodySplitProbe.taken owner home s.waiting good.waiting active
  have save := NativeSoftBodySplitWake.collected owner home ports.root addr (settled.touched.filter (live addr store)) blocked.2 dormant.1
  have debit := matched.2.2
  change settled.meter.work+HeapDeleteCost.workPotential settled.meter.heap.forest+31*0+257*(order.entries.size.log2+1)*0≤
    0+HeapDeleteCost.workPotential q.forest+31*settled.meter.positions+257*(order.entries.size.log2+1)*settled.meter.rebuilds+
    ((changed addr s active body).length+settled.pops+settled.writes) at debit
  rw [NativeSoftBodyHeapClosure.empty_credit order q empty] at debit
  have oldBill := good.metered
  let snap := {book.physical with bank:=store.view addr}
  have sent := NativePassiveDeltas.deliver_exact addr dispatch handle z book.next snap (fun c => cuts (ports.destination c)) store rfl
  have afterDone : out.book.physical.bank.done=(store.view addr).done := sent.done
  have beforeDone : (s.storage.view addr).done=book.physical.bank.done := congrArg RawRetirement.Bank.done good.base.1
  have popRows := NativeSoftBodyHeapClosure.close_stock addr order gate q empty rows.internal s.storage (changed addr s active body)
    found
  have pc := popRows.1
  have wc := popRows.2
  change settled.pops+NativeSoftBodyHeapClosure.stock addr (fun _ => 1) (s.storage.view addr).done=
    NativeSoftBodyHeapClosure.stock addr (fun _ => 1) (store.view addr).done at pc
  change settled.writes+NativeSoftBodyHeapClosure.stock addr (fun t => (rows.internal t).length) (s.storage.view addr).done=
    NativeSoftBodyHeapClosure.stock addr (fun t => (rows.internal t).length) (store.view addr).done at wc
  rw [beforeDone,←afterDone] at pc wc
  rw [←funext widths] at wc
  refine ⟨base.1,base.2,save.1,?_,?_,?_,?_,?_,?_,good.warm,?_,?_,?_,?_⟩
  · change s.priorityWork+settled.meter.work≤s.priorityBudget+(31*settled.meter.positions+
      257*(order.entries.size.log2+1)*settled.meter.rebuilds+(changed addr s active body).length+settled.pops+settled.writes)
    omega
  · have localFee := NativeSoftBodyFastRows.work_ready addr order gate (NativeSoftBodyFastRows.gate_down ports cuts f mono) narrow
      q empty rows.internal s.storage (changed addr s active body) found
    let tickets := (take body s.inbox).1
    let waiting := blocked.1
    have width : (changed addr s active body).length=tickets.length+waiting.length := by simp [changed,tickets,waiting,blocked]
    change settled.meter.work≤32*((changed addr s active body).length+settled.pops+settled.writes)+257*(order.entries.size.log2+1)*settled.pops at localFee
    rw [width,Nat.mul_assoc] at localFee
    change s.priorityWork+settled.meter.work≤32*(s.drained+tickets.length+(s.revisits+waiting.length)+(s.pops+settled.pops)+(s.rowWrites+settled.writes))+
      257*(s.weightedPops+(order.entries.size.log2+1)*settled.pops)
    have prior := good.priority
    omega
  · let depth := order.entries.size.log2+1
    change s.revisits+blocked.1.length≤s.largeRevisits+(if depth<blocked.1.length then blocked.1.length else 0)+
      (s.weightedPops+depth*settled.pops)
    have prior := good.smallPaid
    by_cases large : depth<blocked.1.length
    · rw [ite_eq_left large]; omega
    · rw [ite_eq_right large]
      have issued := NativeSoftBodySplitProbe.released s.waiting ports.root wake ready depth
      change blocked.1=[] ∨ depth<blocked.1.length ∨ ∃i∈blocked.1,ready i=true at issued
      rcases issued with none|tooMany|⟨i,_,due⟩
      · rw [none,List.length_nil]; omega
      · exact (large tooMany).elim
      · have earned := NativeSoftBodySurvivorReplay.productive addr order gate q empty rows.internal s.storage
          (changed addr s active body) found i due
        change 0<settled.pops at earned
        have enough : depth≤depth*settled.pops := Nat.le_mul_of_pos_right _ earned
        omega
  · exact Nat.add_le_add good.probesPaid (NativeSoftBodySplitProbe.work s.waiting ports.root wake ready _)
  · change s.hookCredits+(order.entries.size.log2+1)≤(book.next+1)*(n.log2+1)
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add good.hookBound (Nat.add_le_add_right (log_le (capacity addr order narrow)) 1)
  · change s.weightedPops+(order.entries.size.log2+1)*settled.pops≤(n.log2+1)*(s.pops+settled.pops)
    rw [Nat.mul_add]
    exact Nat.add_le_add good.popBound (Nat.mul_le_mul_right _ (Nat.add_le_add_right (log_le (capacity addr order narrow)) 1))
  · change s.largeRevisits+(if order.entries.size.log2+1<blocked.1.length then blocked.1.length else 0)≤(book.next+1)*n
    rw [Nat.add_mul,Nat.one_mul]
    apply Nat.add_le_add good.revisitBound
    split
    · exact NativeSoftBodySplitProbe.capacity owner home s.waiting good.waiting active
    · exact Nat.zero_le _
  · change s.pops+settled.pops≤NativeSoftBodyHeapClosure.stock addr (fun _ => 1) out.book.physical.bank.done
    have prev := good.popStock
    omega
  · change s.rowWrites+settled.writes≤NativeSoftBodyHeapClosure.stock addr degree out.book.physical.bank.done
    have prev := good.rowStock
    omega
  intro t j owns done p written
  let prior := take body s.inbox
  let front := fun y => cuts (ports.destination y)
  let batch := NativeSoftBodyNotifications.receive addr owner dispatch handle z book.next snap front store prior.2
  have added := NativeSoftBodyNotifications.collected addr owner batch.1.receipts prior.2
    (NativeSoftBodyTransaction.take_valid owner body s.inbox good.base.2.1).1
  change addr.slot t∈batch.2.pending.get j ∨ NativeSoftBodySplitWake.Member wait (addr.slot t) j
  by_cases extReceipt : t∈batch.1.receipts
  · exact .inl ((added.2.2 _ j).mpr (.inr ⟨⟨t,extReceipt,rfl⟩,owns⟩))
  · have sync : batch.1.storage.view addr=batch.1.physical.1.bank := sent.valid
    change (batch.1.storage.view addr).done t=none at done
    change (batch.1.storage.view addr).raw t=some p at written
    rw [sync] at done written
    have paid : (store.view addr).raw t=some p := (sent.raw t extReceipt).symm.trans written
    have pending : (store.view addr).done t=none := (congrFun sent.done t).symm.trans done
    by_cases internal : t∈settled.touched
    · exact .inr ((save.2.1 _ j).mpr (.inr ⟨⟨t,List.mem_filter.mpr ⟨internal,alive addr pending paid⟩,rfl⟩,owns⟩))
    · have absent := fun seen => internal (matched.2.1.symm ▸ seen)
      obtain ⟨miss,raw,unpaid⟩ := dense.2 t absent
      rw [same] at pending paid
      have old := good.covers t j owns (unpaid.symm.trans pending) p (raw.symm.trans paid)
      rcases old with ext|waited
      · have away : body≠some j := fun here => miss (notified addr s _ body t j here ext)
        exact .inl ((added.2.2 _ j).mpr (.inl (kept owner s.inbox good.base.2.1 body j away _ ext)))
      · rcases dormant.2 _ j waited with kept|released
        · exact .inr ((save.2.1 _ j).mpr (.inl kept))
        · exact False.elim (miss (woken addr s active body t released))

theorem actual (widths : ∀t,degree t=(rows.internal t).length) (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t) (order : TicketOrder T) (q : NativeSoftBodyReadyHeap.Heap order) (empty : NativeSoftBodyHeapClosure.Empty order q)
    (ordered : order.entries.toList=rows.tickets) (body : Option (Fin b))
    (assigned : Scope addr owner order body) (narrow : ∀t,(order.positions t).length≤1)
    (mono : ∀t,Monotone (ports.adjust t)) (cuts : A→Cut ℝ) (handle : A) (z : ℝ) (book : Book A T)
    (s : Carry n b) (good : Valid addr owner home degree book s) :
    let out := transact addr owner home dispatch order q body cuts handle z book s
    (out.book,out.offers)=ClosedPhysicalRoot.work ports rows cuts handle z book ∧ Valid addr owner home degree out.book out.carry :=
  onFrontierFor addr owner home degree dispatch widths order q empty ordered body body narrow mono cuts handle z book s good
    (frontier addr owner home degree s good order body assigned cuts (ClosedPhysicalRoot.event ports handle z book.next) rooted)

end UndirectedSSSP.NativeSoftBodyFrontierTransaction
