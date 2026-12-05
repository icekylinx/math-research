import NativeSoftBodyHomeService
import NativeSoftBodyGrowingSupply
import NativeSoftBodyParkedGuard

/-! Run the handled donor and tagged master on the actual arrived prices,
then close one physical transaction from its newly populated inbox and the
current-root guard. The previous and future sleeper lists are never read. -/

noncomputable section
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeSoftBodyHomeNative
open scoped NNReal
open NativeSoftBodyGrowingService (Good)
open NativeSoftBodyGrowingInput (State)
open NativeSoftBodyFrontierTransaction (Carry Valid Scope)
open NativeSoftBodyHomeCoverage (Past)
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyFusedRoster (Directory)
open IndexedPassiveRetirement (Addressing TicketOrder)
open ClosedPhysicalRoot (Book Ports)
open NativeCuts (Cut)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
variable {A T V I : Type} [DecidableEq T] {G : Graph V ℝ≥0 I} {pt : T→V}
variable {g : MarkTree.Tree ℝ} {v : NativeVirtualTree.View g} {p : NativeWarmPaths.Spine v.tree}
variable {physical : NativeColdGeometry.View A none g}
variable (addr : Addressing T n) (body : Fin n→Option (Fin b)) (home : Fin n→Nat) (degree : T→Nat)
variable (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index) (owners : Array Nat)
variable (headers : NativeSoftBodyWarmProgram.Page room) (dir : Directory n p.width) (cursor : WarmCursor.Cursor)
variable (ports : Ports A T) {rows : GraphRows G pt} (dispatch : IndexedNativeCalendar.Dispatch ports rows ra rr)

def run (at_ : At v p physical) (s : State n p.width b) (order : TicketOrder T) (q : NativeSoftBodyReadyHeap.Heap order)
    (which : Fin b) (cuts : A→Cut ℝ) (a : A) (key : ℝ) (book : Book A T)
    (tab : Vector (List (NativeSoftBodyHomeCalendar.Event n)) b) :=
  let c := s.bank.shared.carry
  let feed := NativeSoftBodyGrowingHook.feed addr body compare src owners headers dir cursor ports at_ c.storage s (c.inbox.pending.get which)
  let poll := NativeSoftBodyGrowingPoll.drain v p physical body compare src owners dir at_ feed.state.bank
  let after_ := NativeSoftBodyGrowingRestore.closeList owners headers dir cursor {feed.state with bank:=poll.bank} poll.closeNow
  let served := NativeSoftBodyHomeService.run addr body home order (some which) q cuts a key book dispatch tab after_.bank.shared.carry
  let bank := after_.bank
  let result := {after_ with bank:={bank with shared:={bank.shared with carry:=served.retained}}}
  (result,feed.unplaced,feed.rawReads,poll.probes,served)

theorem checked (at_ : At v p physical) (s : State n p.width b) (order : TicketOrder T)
    (q : NativeSoftBodyReadyHeap.Heap order) (empty : NativeSoftBodyHeapClosure.Empty order q)
    (which : Fin b) (scoped : Scope addr body order (some which)) (cuts : A→Cut ℝ) (a : A) (key : ℝ)
    (book : Book A T) (good : Good addr body home degree book s.bank) (registered : List T)
    (past : Past addr body home registered ports.root s.bank.shared.carry)
    (parked : NativeSoftBodyParkedGuard.Parked s.bank.shared.carry)
    (widths : ∀t,degree t=(rows.internal t).length) (ordered : order.entries.toList=rows.tickets)
    (subset : ∀t∈order.entries.toList,t∈registered) (narrow : ∀t,(order.positions t).length≤1)
    (mono : ∀t,Monotone (ports.adjust t)) (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t)
    (cur : Fin r) (date : cur.val=ports.root) :
    let tab := NativeSoftBodyHomeDirectory.rows body home cur (NativeSoftBodyHomeDirectory.table addr home r registered)
    let out := run addr body home compare src owners headers dir cursor ports dispatch at_ s order q which cuts a key book tab
    let service := out.2.2.2.2
    (service.tx.book,service.tx.offers)=ClosedPhysicalRoot.work ports rows cuts a key book ∧
      Good addr body home degree service.tx.book out.1.bank ∧
      Past addr body home registered ports.root out.1.bank.shared.carry ∧
      NativeSoftBodyParkedGuard.Parked out.1.bank.shared.carry ∧
      service.rowReads=(tab.get which).length ∧ service.journalReads=service.tx.touched.length+service.tx.receipts.length := by
  let c := s.bank.shared.carry
  let xs := c.inbox.pending.get which
  let feed := NativeSoftBodyGrowingHook.feed addr body compare src owners headers dir cursor ports at_ c.storage s xs
  let poll := NativeSoftBodyGrowingPoll.drain v p physical body compare src owners dir at_ feed.state.bank
  let stage := {feed.state with bank:=poll.bank}
  let close := NativeSoftBodyGrowingRestore.closeList owners headers dir cursor stage poll.closeNow
  have first := NativeSoftBodyGrowingHook.fed addr body home degree compare src owners headers dir cursor ports at_ c.storage book s
    ⟨good.held,good.carry⟩ xs
  have locals := NativeSoftBodyGrowingLocals.feed body compare src owners headers dir cursor addr ports at_ c.storage s good.locals xs
  have polls := NativeSoftBodyGrowingService.polled addr body home degree compare src owners dir at_ book feed.state.bank
    ⟨locals,first.1.1,first.1.2⟩ (3*p.width+1)
  have final := NativeSoftBodyGrowingService.drained addr body home degree owners headers cursor book stage dir poll.closeNow polls
  let P := fun c => Valid addr body home degree book c ∧ Past addr body home registered ports.root c ∧ NativeSoftBodyParkedGuard.Parked c
  have keep (st : Carry n b) (ok : P st) (x : Fin n) : P (NativeSoftBodyGrowingDelivery.note body st x) := by
    have installed := NativeSoftBodyPending.offered body st.inbox ok.1.base.2.1 x
    refine ⟨NativeSoftBodyGrowingDelivery.noted body addr home degree book st ok.1 x,?_,ok.2.2⟩
    intro t listed j belongs older alive z value
    exact (installed.2 _ j).mpr (.inr (ok.2.1 t listed j belongs older alive z value))
  have h₁ : P feed.state.bank.shared.carry :=
    NativeSoftBodyGrowingSupply.fed body P keep compare src owners headers dir cursor addr ports at_ c.storage s ⟨good.carry,past,parked⟩ xs
  have h₂ : P poll.bank.shared.carry :=
    NativeSoftBodyGrowingSupply.polled body P keep compare src owners dir at_ _ _ h₁
  have h₃ : P close.bank.shared.carry := by
    change P ((NativeSoftBodyGrowingRestore.closeList owners headers dir cursor stage poll.closeNow).bank.shared.carry)
    rw [NativeSoftBodyGrowingSupply.closed owners headers cursor dir stage poll.closeNow]
    exact h₂
  have serve := NativeSoftBodyHomeService.checked addr body home degree order (some which) q cuts a key book dispatch
    empty widths ordered narrow mono registered close.bank.shared.carry final.carry h₃.2.1 scoped subset rooted cur date
  exact ⟨serve.1,⟨final.locals,final.held,serve.2.1⟩,serve.2.2.1,⟨serve.2.2.2.1.trans h₃.2.2.1,serve.2.2.2.2.1.trans h₃.2.2.2⟩,serve.2.2.2.2.2⟩

end UndirectedSSSP.NativeSoftBodyHomeNative
