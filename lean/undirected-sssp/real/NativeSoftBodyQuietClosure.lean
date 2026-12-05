import NativeSoftBodyIndexedPrices

/-! Service a retained physical hook from its pending exterior receipts
and the adjusted-price index. Both waiting generations stay parked.
Repair the index using the internal and exterior journals of this call. -/
noncomputable section
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeSoftBodyQuietClosure
open scoped NNReal
open NativeCuts (Cut)
open IndexedPassiveRetirement (Addressing Storage TicketOrder)
open NativeSoftBodyPriceTrie (Hit)
open NativeSoftBodyIndexedPrices (Page Ready)
open NativeSoftBodyFrontierTransaction (Carry Valid Scope changed Detailed)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open ClosedPhysicalRoot (Ports Book)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Report (T : Type) where
  tickets : List T
  leaves : Nat
  checks : Nat
  failed : Nat

variable {A T V I : Type} (addr : Addressing T n) (owner : Fin n→Option (Fin b))
variable (home ordinal : Fin n→Nat) (bias : Fin n→ℝ) (degree : T→Nat)

def search (compare : DecidableLE ℝ) (root : Nat) (body : Option (Fin b)) (cut : Nat→Cut ℝ)
    (p : Page n) (order : TicketOrder T) : Report T :=
  match body with
  | none => ⟨[],0,0,0⟩
  | some j =>
    let found := NativeSoftBodyPriceReport.visit compare root j.val cut p
    let tickets := (found.emit []).filterMap fun x =>
      let t := addr.decode x.ticket
      if NativeSoftBodySurvivorReplay.listed order t then some t else none
    ⟨tickets,found.reported,found.checks,found.failed⟩

theorem billed (compare : DecidableLE ℝ) (root : Nat) (body : Option (Fin b)) (cut : Nat→Cut ℝ)
    (p : Page n) (order : TicketOrder T) :
    let found := search addr compare root body cut p order
    found.checks≤1+2*((n.log2+1)*found.leaves+found.failed) := by
  cases body with
  | none => exact Nat.zero_le _
  | some j => exact (NativeSoftBodyPriceReport.measured compare root j.val cut p []).2

def post (s : Carry n b) (xs : List T) : Carry n b :=
  {s with inbox:=NativeSoftBodyNotifications.collect addr owner xs s.inbox,arrivals:=s.arrivals+xs.length}

theorem posted (book : Book A T) (s : Carry n b) (ok : Valid addr owner home degree book s) (xs : List T) :
    Valid addr owner home degree book (post addr owner s xs) := by
  obtain ⟨good,bill,member⟩ := NativeSoftBodyNotifications.collected addr owner xs s.inbox ok.base.2.1
  have prior := ok.base.2.2
  refine {ok with base:=⟨ok.base.1,good,?_⟩,covers:=?_}
  · change NativeSoftBodyPending.volume (NativeSoftBodyNotifications.collect addr owner xs s.inbox)+s.drained≤
      s.arrivals+xs.length
    omega
  · intro t j owned alive z stored
    rcases ok.covers t j owned alive z stored with pending|waiting
    · exact .inl ((member _ _).mpr (.inl pending))
    · exact .inr waiting

variable {G : Graph V ℝ≥0 I} {pt : T→V} {ports : Ports A T} {rows : GraphRows G pt}
variable (order : TicketOrder T) (body : Option (Fin b)) (cut : Nat→Cut ℝ)
variable (cuts : A→Cut ℝ) (handle : A) (key : ℝ) (book : Book A T)

def Enough (ports : Ports A T) (s : Carry n b) : Prop :=
  let f := ClosedPhysicalRoot.event ports handle key book.next
  let gate := RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts f⟩ : RawRetirement.Event T ℝ≥0)
  NativeSoftBodyFrontier.ReadyFrontier addr order gate s.storage (changed addr s (none,none) body)

theorem complete (compare : DecidableLE ℝ) (assigned : Scope addr owner order body)
    (sequence_ : NativeSoftBodyPriceReport.Ordered cut)
    (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t)
    (priced : ∀t z,ports.adjust t z=bias (addr.slot t)+(z:ℝ))
    (ceiling : ∀t,(cuts (ports.ticket t)).Included (cut (ordinal (addr.slot t))))
    (s : Carry n b) (valid : Valid addr owner home degree book s)
    (p : Page n) (index : Ready addr owner home ordinal bias s.storage p) :
    let out := search addr compare ports.root body cut p order
    Enough addr order body cuts handle key book ports (post addr owner s out.tickets) := by
  intro out t registered raw eligible
  obtain ⟨j,here,belongs⟩ := assigned t registered
  subst body
  obtain ⟨alive,known,passed⟩ := RawRetirement.eligible_some.mp eligible
  change (s.storage.view addr).done t=none at alive
  change (s.storage.view addr).raw t=some raw at known
  change ClosedPhysicalRoot.gate ports cuts (ClosedPhysicalRoot.event ports handle key book.next) t raw=true at passed
  classical
  unfold ClosedPhysicalRoot.gate at passed
  have gate := of_decide_eq_true passed
  let i := addr.slot t
  let x : Hit n := ⟨i,j.val,home i,ordinal i,bias i+(raw:ℝ)⟩
  have seen := NativeSoftBodyIndexedPrices.seen addr owner home ordinal bias s.storage p index t j belongs alive raw known
  have due : NativeSoftBodyPriceReport.Due ports.root j.val cut x := by
    refine ⟨rfl,?_⟩
    change home (addr.slot t)<ports.root ∨
      home (addr.slot t)=ports.root ∧ (cut (ordinal (addr.slot t))).Admits (bias (addr.slot t)+(raw:ℝ))
    rcases gate with early|⟨now,admitted⟩
    · exact .inl ((rooted t).trans_lt early)
    · by_cases old : home (addr.slot t)<ports.root
      · exact .inl old
      · refine .inr ⟨le_antisymm ((rooted t).trans now.le) (Nat.le_of_not_gt old),?_⟩
        rw [←priced]
        exact ceiling t admitted
  have returned := (NativeSoftBodyPriceReport.exact_ compare ports.root j.val cut sequence_ p index.1 [] x).mpr
    (.inl ⟨seen,due⟩)
  have sent : t∈out.tickets := by
    apply List.mem_filterMap.mpr
    refine ⟨x,returned,?_⟩
    have listed := (NativeSoftBodySurvivorReplay.listed_iff order t).mpr registered
    simp [x,i,addr.decode_slot,listed]
  have names := (NativeSoftBodyNotifications.collected addr owner out.tickets s.inbox valid.base.2.1).2.2
  apply List.mem_map.mpr
  refine ⟨addr.slot t,List.mem_append_left _ ?_,addr.decode_slot t⟩
  exact (names _ _).mpr (.inr ⟨⟨t,sent,rfl⟩,belongs⟩)

variable [DecidableEq T] (dispatch : IndexedNativeCalendar.Dispatch ports rows a r)

private theorem retained (q : NativeSoftBodyReadyHeap.Heap order) (empty : NativeSoftBodyHeapClosure.Empty order q)
    (s : Carry n b) (found : Enough addr order body cuts handle key book ports s) :
    let tx := NativeSoftBodyFrontierTransaction.transactFor addr owner home dispatch order q body none cuts handle key book s
    ∀t,t∉tx.touched++tx.receipts → (tx.carry.storage.view addr).raw t=(s.storage.view addr).raw t ∧
      (tx.carry.storage.view addr).done t=(s.storage.view addr).done t := by
  intro tx t missing
  let f := ClosedPhysicalRoot.event ports handle key book.next
  let gate := RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts f⟩ : RawRetirement.Event T ℝ≥0)
  let xs := changed addr s (none,none) body
  let settled := NativeSoftBodyHeapClosure.close addr order gate q rows.internal s.storage xs
  let snap := {book.physical with bank:=settled.store.view addr}
  let front := fun y => cuts (ports.destination y)
  let delivery := NativePassiveDeltas.deliver addr dispatch handle f snap front settled.store
  have matched := NativeSoftBodyHeapClosure.actual_ready addr order gate q empty rows.internal s.storage xs found
  have dense := NativeSoftBodyFrontier.actual_ready addr order gate rows.internal s.storage xs found
  have absent : t∉settled.touched := fun h => missing (List.mem_append_left _ h)
  have exterior : t∉delivery.receipts := fun h => missing (List.mem_append_right _ h)
  have miss := dense.2 t (fun h => absent (matched.2.1.symm ▸ h))
  have sent := NativePassiveDeltas.deliver_exact addr dispatch handle key book.next snap front settled.store rfl
  have sync : delivery.storage.view addr=delivery.physical.1.bank := sent.valid
  have insideRaw : (settled.store.view addr).raw t=(s.storage.view addr).raw t := matched.1.symm ▸ miss.2.1
  have insideDone : (settled.store.view addr).done t=(s.storage.view addr).done t := matched.1.symm ▸ miss.2.2
  change (delivery.storage.view addr).raw t=_ ∧ (delivery.storage.view addr).done t=_
  rw [sync]
  exact ⟨(sent.raw t exterior).trans insideRaw,(congrFun sent.done t).trans insideDone⟩

structure Outcome (A T : Type) (n b : Nat) where
  tx : Detailed A T n b
  page : Page n
  report : Report T

def run (compare : DecidableLE ℝ) (q : NativeSoftBodyReadyHeap.Heap order) (s : Carry n b) (p : Page n) :
    Outcome A T n b :=
  let found := search addr compare ports.root body cut p order
  let ready := post addr owner s found.tickets
  let tx := NativeSoftBodyFrontierTransaction.transactFor addr owner home dispatch order q body none cuts handle key book ready
  let next := NativeSoftBodyIndexedPrices.sync addr owner home ordinal bias tx.carry.storage (tx.touched++tx.receipts) p
  ⟨tx,next,found⟩

theorem checked (compare : DecidableLE ℝ) (q : NativeSoftBodyReadyHeap.Heap order) (empty : NativeSoftBodyHeapClosure.Empty order q)
    (widths : ∀t,degree t=(rows.internal t).length) (ordered : order.entries.toList=rows.tickets)
    (assigned : Scope addr owner order body) (narrow : ∀t,(order.positions t).length≤1)
    (mono : ∀t,Monotone (ports.adjust t)) (sequence_ : NativeSoftBodyPriceReport.Ordered cut)
    (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t)
    (priced : ∀t z,ports.adjust t z=bias (addr.slot t)+(z:ℝ))
    (ceiling : ∀t,(cuts (ports.ticket t)).Included (cut (ordinal (addr.slot t))))
    (s : Carry n b) (valid : Valid addr owner home degree book s) (p : Page n)
    (index : Ready addr owner home ordinal bias s.storage p) :
    let out := run addr owner home ordinal bias order body cut cuts handle key book dispatch compare q s p
    (out.tx.book,out.tx.offers)=ClosedPhysicalRoot.work ports rows cuts handle key book ∧
    Valid addr owner home degree out.tx.book out.tx.carry ∧
    Ready addr owner home ordinal bias out.tx.carry.storage out.page ∧
    out.tx.carry.revisits=s.revisits ∧ out.tx.carry.futureRevisits=s.futureRevisits ∧
    out.report.checks≤1+2*((n.log2+1)*out.report.leaves+out.report.failed) := by
  let report := search addr compare ports.root body cut p order
  let ready := post addr owner s report.tickets
  have good := posted addr owner home degree book s valid report.tickets
  have found : Enough addr order body cuts handle key book ports ready :=
    complete addr owner home ordinal bias degree order body cut cuts handle key book compare assigned sequence_
      rooted priced ceiling s valid p index
  let tx := NativeSoftBodyFrontierTransaction.transactFor addr owner home dispatch order q body none cuts handle key book ready
  have actual := NativeSoftBodyFrontierTransaction.onFrontierFor addr owner home degree dispatch widths order q empty
    ordered body none narrow mono cuts handle key book ready good found
  have quiet := retained addr owner home order body cuts handle key book dispatch q empty ready found
  have next := NativeSoftBodyIndexedPrices.updated addr owner home ordinal bias ready.storage tx.carry.storage
    (tx.touched++tx.receipts) p index quiet
  exact ⟨actual.1,actual.2,next,Nat.add_zero _,Nat.add_zero _,billed addr compare ports.root body cut p order⟩

end UndirectedSSSP.NativeSoftBodyQuietClosure
