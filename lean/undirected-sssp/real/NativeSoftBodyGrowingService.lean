import NativeSoftBodyGrowingLocals
import NativeSoftBodyGrowingRestore

/-! One observed hook first services its actual pending raw prices, then drains
the same handled master, expires its nonmatching temporary groups, and makes
exactly one retained passive closure and exterior transfer. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingService
open scoped NNReal
open NativeSoftBodyGrowingAt (Bank perform decision)
open NativeSoftBodyGrowingInput (State Held)
open NativeSoftBodyGrowingLocals (Locals)
open NativeSoftBodyGrowingDelivery (Shared)
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyFrontierTransaction (Valid Scope)
open IndexedPassiveRetirement (Addressing TicketOrder)
open ClosedPhysicalRoot (Book Ports)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open NativeCuts (Cut)

variable {T A V I : Type} [DecidableEq T] (addr : Addressing T n) (body : Fin n→Option (Fin b))
variable (home : Fin n→Nat) (degree : T→Nat)
variable {g : MarkTree.Tree ℝ} {v : NativeVirtualTree.View g} {p : NativeWarmPaths.Spine v.tree}
variable {physical : NativeColdGeometry.View A none g}
variable (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index) (owners : Array Nat)
variable (headers : NativeSoftBodyWarmProgram.Page room) (dir : Directory n p.width) (cursor : WarmCursor.Cursor)

structure Good (book : Book A T) (bank : Bank n m b) : Prop where
  locals : Locals bank
  held : Held bank
  carry : Valid addr body home degree book bank.shared.carry

theorem initial (book : Book A T) (empty : ∀t,book.physical.bank.raw t=none)
    (tree : MarkTree.Tree ℝ) (ticket : Fin n→MarkTree.Site tree) (base m : Nat) :
    Good addr body home degree book
      (NativeSoftBodyGrowingAt.start tree ticket base m (NativeSoftBodyFrontierTransaction.start addr book)) := by
  let carry := NativeSoftBodyFrontierTransaction.start (b:=b) addr book
  have words := NativeSoftBodyGrowingAt.started tree ticket base m carry
  exact ⟨words.1,NativeSoftBodyGrowingInput.initialHeld tree ticket base m carry,
    NativeSoftBodyFrontierTransaction.initial addr body home degree book empty⟩

theorem applied (a : At v p physical) (book : Book A T) (s : Bank n p.width b) (ok : Good addr body home degree book s)
    (answer : NativeWarmHook.Decision p.width) :
    Good addr body home degree book (perform body compare src owners dir a s answer) := by
  cases answer with
  | stop => exact ⟨ok.locals,ok.held,ok.carry⟩
  | update act => exact ⟨ok.locals,ok.held,ok.carry⟩
  | release i cap =>
    cases entry : s.active.get i with
    | some old => simpa only [perform,entry] using
        (show Good addr body home degree book {s with work:=s.work+2} from ⟨ok.locals,ok.held,ok.carry⟩)
    | none =>
      let test := NativeSoftBodyLiveTransfer.Test.admits compare src dir.donor.slots (NativeSoftBodyGrowingAt.frame owners a)
      let opened := NativeSoftBodyGrowingDelivery.opening body s.shared (s.base.get i) cap (dir.donor.ranges.get i) test
      let new_ : NativeSoftBodyGrowingAt.Session n := ⟨opened.2.1,opened.1⟩
      obtain ⟨fresh,valid⟩ := NativeSoftBodyGrowingTransaction.opened addr body home degree book s.shared ok.carry
        (s.base.get i) (ok.locals i) cap (dir.donor.ranges.get i) test
      simp only [perform,entry]
      refine ⟨ok.locals,?_,valid⟩
      intro j active seen
      change (NativeDonorBank.set s.active i (some new_)).get j=some active at seen
      rw [NativeDonorBank.read_set] at seen
      by_cases eq : j=i
      · subst j
        have same : new_=active := Option.some.inj (by simpa using seen)
        subst active
        exact fresh
      · exact ok.held j active (by simpa only [ite_eq_right eq] using seen)

theorem polled (a : At v p physical) (book : Book A T) (s : Bank n p.width b)
    (ok : Good addr body home degree book s) (fuel : Nat) :
    Good addr body home degree book
      (NativeSoftBodyGrowingPoll.loop v p physical body compare src owners dir a fuel s).bank := by
  induction fuel generalizing s with
  | zero => exact ok
  | succ fuel ih =>
    let answer := decision src owners a dir s.master
    by_cases keep : NativeSoftBodyMasterDrain.enabled s.master.store answer=true
    · simpa only [NativeSoftBodyGrowingPoll.loop,show NativeSoftBodyMasterDrain.enabled s.master.store
        (decision src owners a dir s.master)=true from keep,ite_true] using
        ih (perform body compare src owners dir a s answer) (applied addr body home degree compare src owners dir a book s ok answer)
    · simp only [NativeSoftBodyGrowingPoll.loop,show ¬NativeSoftBodyMasterDrain.enabled s.master.store
        (decision src owners a dir s.master)=true from keep,ite_false]
      exact ⟨ok.locals,ok.held,ok.carry⟩

theorem closed (book : Book A T) (s : State n m b) (d : Directory n m) (i : Fin m)
    (ok : Good addr body home degree book s.bank) :
    Good addr body home degree book (NativeSoftBodyGrowingRestore.closeOne owners headers d cursor s i).bank := by
  let out := NativeSoftBodyGrowingRestore.closeOne owners headers d cursor s i
  have words := NativeSoftBodyGrowingRestore.closed owners headers d cursor s i
  refine ⟨?_,?_,?_⟩
  · intro j
    by_cases eq : j=i
    · subst j
      cases entry : s.bank.active.get i with
      | none => simpa only [NativeSoftBodyGrowingRestore.closeOne,entry] using ok.locals i
      | some session => exact (NativeSoftBodyGrowingRestore.paid owners headers d cursor s ok.held i session entry).1
    · rw [(words.2.2.1 j eq).2]
      exact ok.locals j
  · intro j active seen
    by_cases eq : j=i
    · subst j
      rw [words.1] at seen
      contradiction
    · rw [(words.2.2.1 j eq).2]
      exact ok.held j active ((words.2.2.1 j eq).1.symm.trans seen)
  · rw [words.2.1]
    exact ok.carry

theorem drained (book : Book A T) (s : State n m b) (d : Directory n m) (xs : List (Fin m))
    (ok : Good addr body home degree book s.bank) :
    Good addr body home degree book (NativeSoftBodyGrowingRestore.closeList owners headers d cursor s xs).bank := by
  induction xs generalizing s with
  | nil => exact ok
  | cons i xs ih => exact ih _ (closed addr body home degree owners headers cursor book s d i ok)

variable {G : Graph V ℝ≥0 I} {pt : T→V} (ports : Ports A T) {rows : GraphRows G pt}
variable (dispatch : IndexedNativeCalendar.Dispatch ports rows ra rr)

def run (a : At v p physical) (s : State n p.width b) (order : TicketOrder T)
    (q : NativeSoftBodyReadyHeap.Heap order) (which : Fin b) (cuts : A→Cut ℝ)
    (handle : A) (key : ℝ) (book : Book A T) :=
  let c := s.bank.shared.carry
  let batch := NativeSoftBodyGrowingHook.feed addr body compare src owners headers dir cursor ports a c.storage s (c.inbox.pending.get which)
  let polls := NativeSoftBodyGrowingPoll.drain v p physical body compare src owners dir a batch.state.bank
  let post := NativeSoftBodyGrowingRestore.closeList owners headers dir cursor {batch.state with bank:=polls.bank} polls.closeNow
  let tx := NativeSoftBodyFrontierTransaction.transactFor addr body home dispatch order q (some which) (some which)
    cuts handle key book post.bank.shared.carry
  let bank := post.bank
  let next := {post with bank:={bank with shared:={bank.shared with carry:=tx.carry}}}
  (next,batch.unplaced,batch.rawReads,polls.probes,tx)

theorem checked (a : At v p physical) (s : State n p.width b) (order : TicketOrder T)
    (q : NativeSoftBodyReadyHeap.Heap order) (empty : NativeSoftBodyHeapClosure.Empty order q)
    (which : Fin b) (scope : Scope addr body order (some which)) (cuts : A→Cut ℝ) (handle : A) (key : ℝ)
    (book : Book A T) (ok : Good addr body home degree book s.bank)
    (widths : ∀t,degree t=(rows.internal t).length) (ordered : order.entries.toList=rows.tickets)
    (narrow : ∀t,(order.positions t).length≤1) (mono : ∀t,Monotone (ports.adjust t))
    (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t) :
    let out := run addr body home compare src owners headers dir cursor ports dispatch a s order q which cuts handle key book
    let tx := out.2.2.2.2
    (tx.book,tx.offers)=ClosedPhysicalRoot.work ports rows cuts handle key book ∧
      Good addr body home degree tx.book out.1.bank ∧ out.2.2.1=(s.bank.shared.carry.inbox.pending.get which).length := by
  let c := s.bank.shared.carry
  let xs := c.inbox.pending.get which
  let inputs := NativeSoftBodyGrowingHook.feed addr body compare src owners headers dir cursor ports a c.storage s xs
  obtain ⟨ready,reads,_⟩ := NativeSoftBodyGrowingHook.fed addr body home degree compare src owners headers dir cursor
    ports a c.storage book s ⟨ok.held,ok.carry⟩ xs
  have base := NativeSoftBodyGrowingLocals.feed body compare src owners headers dir cursor addr ports a c.storage s ok.locals xs
  let polls := NativeSoftBodyGrowingPoll.drain v p physical body compare src owners dir a inputs.state.bank
  have then_ := polled addr body home degree compare src owners dir a book inputs.state.bank ⟨base,ready.1,ready.2⟩ (3*p.width+1)
  let stage := {inputs.state with bank:=polls.bank}
  let post := NativeSoftBodyGrowingRestore.closeList owners headers dir cursor stage polls.closeNow
  have now := drained addr body home degree owners headers cursor book stage dir polls.closeNow then_
  let before := post.bank.shared.carry
  have coverage := NativeSoftBodyFrontierTransaction.frontier addr body home degree before now.carry order (some which) scope cuts
    (ClosedPhysicalRoot.event ports handle key book.next) rooted
  have done_ := NativeSoftBodyFrontierTransaction.onFrontierFor addr body home degree dispatch widths order q empty ordered
    (some which) (some which) narrow mono cuts handle key book before now.carry coverage
  exact ⟨done_.1,⟨now.locals,now.held,done_.2⟩,reads⟩

end UndirectedSSSP.NativeSoftBodyGrowingService
