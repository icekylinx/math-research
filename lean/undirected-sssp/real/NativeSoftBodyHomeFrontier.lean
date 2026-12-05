import NativeSoftBodyHomeCoverage
import NativeSoftBodyQuietClosure

/-! Restrict the fallback guard to the registered current-root bucket.
Its full scan is charged. Older raw prices are already in the physical
inbox and a later ticket cannot pass the real gate. -/

noncomputable section
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeSoftBodyHomeFrontier
open scoped NNReal
open NativeSoftBodyFrontierTransaction (Carry Valid Scope)
open NativeSoftBodyHomeCalendar (Event send)
open NativeSoftBodyHomeCoverage (Past)
open NativeSoftBodyQuietClosure (Enough)
open IndexedPassiveRetirement (Addressing TicketOrder)
open ClosedPhysicalRoot (Book Ports)
open NativeCuts (Cut)
variable {A T : Type} [DecidableEq T] (addr : Addressing T n) (owner : Fin n→Option (Fin b))
variable (home : Fin n→Nat) (degree : T→Nat) (book : Book A T)
variable (ports : Ports A T) (order : TicketOrder T) (cuts : A→Cut ℝ) (a : A) (key : ℝ)

def probe (s : Carry n b) (row : List (Event n)) :=
  let f := ClosedPhysicalRoot.event ports a key book.next
  let gate := RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts f⟩ : RawRetirement.Event T ℝ≥0)
  let admitted := NativeSoftBodySurvivorReplay.ready addr order gate s.storage
  row.filter (fun e => admitted e.2)

def supply (s : Carry n b) (row : List (Event n)) :=
  send owner s (probe addr book ports order cuts a key s row)

theorem found (body : Option (Fin b)) (roster : List T) (s : Carry n b)
    (good : Valid addr owner home degree book s) (past : Past addr owner home roster ports.root s)
    (scoped : Scope addr owner order body) (subset : ∀t∈order.entries.toList,t∈roster)
    (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t) (row : List (Event n))
    (current_ : ∀t∈order.entries.toList,home (addr.slot t)=ports.root → (ports.root,addr.slot t)∈row) :
    let out := supply addr owner book ports order cuts a key s row
    Valid addr owner home degree book out ∧ Enough addr order body cuts a key book ports out ∧
      out.arrivals≤s.arrivals+row.length := by
  let selected := probe addr book ports order cuts a key s row
  let next := send owner s selected
  let f := ClosedPhysicalRoot.event ports a key book.next
  let gate := RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts f⟩ : RawRetirement.Event T ℝ≥0)
  let ready := NativeSoftBodySurvivorReplay.ready addr order gate s.storage
  have posted := NativeSoftBodyHomeCalendar.sent addr owner home degree book s good selected
  have same : next.storage=s.storage := by
    change (NativeSoftBodyHomeCalendar.openAt owner 1 ⟨[selected],0,0⟩ s).2.storage=s.storage
    exact NativeSoftBodyHomeCoverage.storage owner 1 _ _
  refine ⟨posted.1,?_,?_⟩
  · intro t listed z hit
    change RawRetirement.eligible (next.storage.view addr) gate t=some z at hit
    rw [same] at hit
    obtain ⟨j,inBody,belongs⟩ := scoped t listed
    obtain ⟨alive,written,pass⟩ := RawRetirement.eligible_some.mp hit
    change ClosedPhysicalRoot.gate ports cuts f t z=true at pass
    classical
    have leRoot : home (addr.slot t)≤ports.root :=
      (rooted t).trans ((of_decide_eq_true pass).elim Nat.le_of_lt (fun h => h.1.le))
    subst body
    have active : addr.slot t∈next.inbox.pending.get j := by
      apply (posted.2.2 _ _).mpr
      by_cases older : home (addr.slot t)<ports.root
      · exact .inl (past t (subset t listed) j belongs older alive z written)
      · have today := current_ t listed (by omega)
        have yes : ready (addr.slot t)=true := (NativeSoftBodySurvivorReplay.ready_iff addr order gate s.storage _).mpr
          (by rw [addr.decode_slot];exact ⟨listed,z,hit⟩)
        exact .inr ⟨belongs,(ports.root,addr.slot t),List.mem_filter.mpr ⟨today,yes⟩,rfl⟩
    exact List.mem_map.mpr ⟨addr.slot t,List.mem_append_left _ active,addr.decode_slot t⟩
  · have small : selected.length≤row.length := List.length_filter_le ..
    change (send owner s selected).arrivals≤s.arrivals+row.length
    rw [posted.2.1]
    omega

variable {V I : Type} {G : OriginalOutput.Graph V ℝ≥0 I} {pt : T→V} {rows : PhysicalBusiness.GraphRows G pt}
variable (dispatch : IndexedNativeCalendar.Dispatch ports rows ra rr)

def run (body : Option (Fin b)) (q : NativeSoftBodyReadyHeap.Heap order) (s : Carry n b) (row : List (Event n)) :=
  let next := supply addr owner book ports order cuts a key s row
  NativeSoftBodyFrontierTransaction.transactFor addr owner home dispatch order q body none cuts a key book next

theorem checked (body : Option (Fin b)) (q : NativeSoftBodyReadyHeap.Heap order)
    (empty : NativeSoftBodyHeapClosure.Empty order q) (widths : ∀t,degree t=(rows.internal t).length)
    (ordered : order.entries.toList=rows.tickets) (narrow : ∀t,(order.positions t).length≤1)
    (mono : ∀t,Monotone (ports.adjust t)) (roster : List T) (s : Carry n b)
    (good : Valid addr owner home degree book s) (past : Past addr owner home roster ports.root s)
    (scoped : Scope addr owner order body) (subset : ∀t∈order.entries.toList,t∈roster)
    (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t) (row : List (Event n))
    (current_ : ∀t∈order.entries.toList,home (addr.slot t)=ports.root → (ports.root,addr.slot t)∈row) :
    let out := run addr owner home book ports order cuts a key dispatch body q s row
    (out.book,out.offers)=ClosedPhysicalRoot.work ports rows cuts a key book ∧
      Valid addr owner home degree out.book out.carry ∧
      out.carry.revisits=s.revisits ∧ out.carry.futureRevisits=s.futureRevisits := by
  let selected := probe addr book ports order cuts a key s row
  let next := supply addr owner book ports order cuts a key s row
  have enough := found addr owner home degree book ports order cuts a key body roster s good past scoped subset rooted row current_
  have tx := NativeSoftBodyFrontierTransaction.onFrontierFor addr owner home degree dispatch widths order q empty ordered
    body none narrow mono cuts a key book next enough.1 enough.2.1
  have held (xs : List (Event n)) (raw : Carry n b) :
      (send owner raw xs).revisits=raw.revisits ∧ (send owner raw xs).futureRevisits=raw.futureRevisits := by
    induction xs generalizing raw with
    | nil => exact ⟨rfl,rfl⟩
    | cons e xs ih => exact ih (NativeSoftBodyGrowingDelivery.note owner raw e.2)
  exact ⟨tx.1,tx.2,(held selected s).1,(held selected s).2⟩

end UndirectedSSSP.NativeSoftBodyHomeFrontier
