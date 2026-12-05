import NativeSoftBodyHomeFrontier

/-! Preserve the old-root supply invariant using the physical journals of
the same transaction. An untouched old pending address belongs to an away
body. The only new notifications come from actual surviving journal entries. -/

noncomputable section
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeSoftBodyHomeJournals
open scoped NNReal
open NativeSoftBodyFrontierTransaction (Carry Valid changed)
open NativeSoftBodyHomeCoverage (Past)
open NativeSoftBodyQuietClosure (Enough post)
open IndexedPassiveRetirement (Addressing TicketOrder)
open ClosedPhysicalRoot (Book Ports)
open NativeCuts (Cut)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
variable {A T V I : Type} [DecidableEq T] {G : Graph V ℝ≥0 I} {pt : T→V}
variable (addr : Addressing T n) (owner : Fin n→Option (Fin b)) (home : Fin n→Nat) (degree : T→Nat)
variable {ports : Ports A T} {rows : GraphRows G pt} (order : TicketOrder T) (body : Option (Fin b))
variable (cuts : A→Cut ℝ) (a : A) (key : ℝ) (book : Book A T)
variable (dispatch : IndexedNativeCalendar.Dispatch ports rows ra rr)

private theorem away (s : Carry n b) (ok : Valid addr owner home degree book s)
    (j : Fin b) (outside : body≠some j) (x : Fin n) (old : x∈s.inbox.pending.get j) :
    x∈(NativeSoftBodyTransaction.take body s.inbox).2.pending.get j := by
  cases body with
  | none => exact old
  | some i =>
    exact ((NativeSoftBodyPending.taken owner s.inbox ok.base.2.1 i).2 x j).mpr
      ⟨fun eq => outside (congrArg some eq.symm),old⟩

private theorem quiet (q : NativeSoftBodyReadyHeap.Heap order) (empty : NativeSoftBodyHeapClosure.Empty order q)
    (s : Carry n b) (good : Valid addr owner home degree book s)
    (found : Enough addr order body cuts a key book ports s) :
    let tx := NativeSoftBodyFrontierTransaction.transactFor addr owner home dispatch order q body none cuts a key book s
    ∀t,t∉tx.touched++tx.receipts →
      (tx.carry.storage.view addr).raw t=(s.storage.view addr).raw t ∧
      (tx.carry.storage.view addr).done t=(s.storage.view addr).done t ∧
      ∀j,addr.slot t∈s.inbox.pending.get j → addr.slot t∈tx.carry.inbox.pending.get j := by
  intro tx t missing
  let f := ClosedPhysicalRoot.event ports a key book.next
  let gate := RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts f⟩ : RawRetirement.Event T ℝ≥0)
  let xs := changed addr s (none,none) body
  let settled := NativeSoftBodyHeapClosure.close addr order gate q rows.internal s.storage xs
  let snap := {book.physical with bank:=settled.store.view addr}
  let front := fun y => cuts (ports.destination y)
  let prior := NativeSoftBodyTransaction.take body s.inbox
  let delivery := NativeSoftBodyNotifications.receive addr owner dispatch a key book.next snap front settled.store prior.2
  have matched := NativeSoftBodyHeapClosure.actual_ready addr order gate q empty rows.internal s.storage xs found
  have dense := NativeSoftBodyFrontier.actual_ready addr order gate rows.internal s.storage xs found
  have absent : t∉settled.touched := fun h => missing (List.mem_append_left _ h)
  have exterior : t∉delivery.1.receipts := fun h => missing (List.mem_append_right _ h)
  have miss := dense.2 t (fun h => absent (matched.2.1.symm ▸ h))
  have sent := NativePassiveDeltas.deliver_exact addr dispatch a key book.next snap front settled.store rfl
  have sync : delivery.1.storage.view addr=delivery.1.physical.1.bank := sent.valid
  have insideRaw : (settled.store.view addr).raw t=(s.storage.view addr).raw t := matched.1.symm ▸ miss.2.1
  have insideDone : (settled.store.view addr).done t=(s.storage.view addr).done t := matched.1.symm ▸ miss.2.2
  change (delivery.1.storage.view addr).raw t=_ ∧ (delivery.1.storage.view addr).done t=_ ∧ _
  rw [sync]
  refine ⟨(sent.raw t exterior).trans insideRaw,(congrFun sent.done t).trans insideDone,?_⟩
  intro j pending
  have outside : body≠some j := by
    intro here
    apply miss.1
    subst body
    exact List.mem_map.mpr ⟨addr.slot t,List.mem_append_left _ pending,addr.decode_slot t⟩
  have old := away addr owner home degree body book s good j outside _ pending
  have accumulated := NativeSoftBodyNotifications.collected addr owner delivery.1.receipts prior.2
    (NativeSoftBodyTransaction.take_valid owner body s.inbox good.base.2.1).1
  exact (accumulated.2.2 _ j).mpr (.inl old)

def surviving (root : Nat) (s : Carry n b) (xs : List T) :=
  xs.filter (fun t => decide (home (addr.slot t)<root) && NativeSoftBodyFrontierTransaction.live addr s.storage t)

def share (root : Nat) (s : Carry n b) (xs : List T) :=
  post addr owner s (surviving addr home root s xs)

theorem postedAt (limit : Nat) (q : NativeSoftBodyReadyHeap.Heap order) (empty : NativeSoftBodyHeapClosure.Empty order q)
    (s : Carry n b) (valid : Valid addr owner home degree book s) (registered : List T)
    (prior : Past addr owner home registered limit s) (found : Enough addr order body cuts a key book ports s)
    (txGood : let tx := NativeSoftBodyFrontierTransaction.transactFor addr owner home dispatch order q body none cuts a key book s
      Valid addr owner home degree tx.book tx.carry) :
    let tx := NativeSoftBodyFrontierTransaction.transactFor addr owner home dispatch order q body none cuts a key book s
    let xs := tx.touched++tx.receipts
    let next := share addr owner home limit tx.carry xs
    Valid addr owner home degree tx.book next ∧ Past addr owner home registered limit next ∧
      next.arrivals≤tx.carry.arrivals+xs.length := by
  let tx := NativeSoftBodyFrontierTransaction.transactFor addr owner home dispatch order q body none cuts a key book s
  let xs := tx.touched++tx.receipts
  let accepted := surviving addr home limit tx.carry xs
  let next := share addr owner home limit tx.carry xs
  have keep := quiet addr owner home degree order body cuts a key book dispatch q empty s valid found
  have queued := NativeSoftBodyNotifications.collected addr owner accepted tx.carry.inbox txGood.base.2.1
  refine ⟨NativeSoftBodyQuietClosure.posted addr owner home degree tx.book tx.carry txGood accepted,?_,?_⟩
  · intro t listed j owns older alive v raw
    apply (queued.2.2 _ j).mpr
    by_cases in_ : t∈xs
    · apply Or.inr
      refine ⟨⟨t,List.mem_filter.mpr ⟨in_,?_⟩,rfl⟩,owns⟩
      change tx.carry.storage.done.get (addr.slot t)=none at alive
      change tx.carry.storage.raw.get (addr.slot t)=some v at raw
      simp [NativeSoftBodyFrontierTransaction.live,older,alive,raw]
    · have h := keep t in_
      change (tx.carry.storage.view addr).done t=none at alive
      change (tx.carry.storage.view addr).raw t=some v at raw
      exact .inl (h.2.2 j (prior t listed j owns older (h.2.1.symm.trans alive) v (h.1.symm.trans raw)))
  · exact Nat.add_le_add_left (List.length_filter_le ..) _

theorem posted (q : NativeSoftBodyReadyHeap.Heap order) (empty : NativeSoftBodyHeapClosure.Empty order q)
    (s : Carry n b) (valid : Valid addr owner home degree book s) (registered : List T)
    (prior : Past addr owner home registered ports.root s) (found : Enough addr order body cuts a key book ports s)
    (txGood : let tx := NativeSoftBodyFrontierTransaction.transactFor addr owner home dispatch order q body none cuts a key book s
      Valid addr owner home degree tx.book tx.carry) :
    let tx := NativeSoftBodyFrontierTransaction.transactFor addr owner home dispatch order q body none cuts a key book s
    let xs := tx.touched++tx.receipts
    let next := share addr owner home ports.root tx.carry xs
    Valid addr owner home degree tx.book next ∧ Past addr owner home registered ports.root next ∧
      next.arrivals≤tx.carry.arrivals+xs.length :=
  postedAt addr owner home degree order body cuts a key book dispatch ports.root q empty s valid registered prior found txGood

end UndirectedSSSP.NativeSoftBodyHomeJournals
