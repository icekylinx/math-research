import NativeSoftBodyGrowingCrossings
import NativeSoftBodyGrowingRegistration
import NativeSoftBodyCarryLeaf

/-! One actual physical callback uses the current cursor and the page supplied
by its calling clock frame. The resulting physical state, price-bearing work
rejected by this spine, and updated sparse banks remain together. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingCallback
open scoped NNReal
open NativeSoftBodyGrowingInput (State)
open NativeSoftBodyGrowingService (Good)
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyFusedRoster (Directory)
open NativeCappedAuxSweep (Context Action Log log)
open NativeColdOffers (Handles)
open NativeCuts (Cut)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
open MarkTree (Site)
open IndexedPassiveRetirement (TicketOrder)
open NativeSoftBodyFrontierTransaction (Scope)

structure Resident (n m b : Nat) where
  state : State n m b
  cursor : WarmCursor.Cursor
  deferred : List (List (Fin n × ℝ))
  rawReads : Nat
  polls : Nat
  seeks : Nat
  crossings : Nat

variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pt : T→V}
variable {g : MarkTree.Tree ℝ} {v : NativeVirtualTree.View g} {p : NativeWarmPaths.Spine v.tree}
variable {physical : NativeColdGeometry.View A none g}
variable (addr : IndexedPassiveRetirement.Addressing T n) (body : Fin n→Option (Fin b))
variable (home : Fin n→Nat) (degree : T→Nat)
variable (slots : Handles A h) (loc : NativePhysicalCalendar.Addressing A T g)
variable (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index) (owners : Array Nat)
variable (headers : NativeSoftBodyWarmProgram.Page room) (dir : Directory n p.width)
variable {rows : GraphRows G pt} (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows ra rr)

def context (m : Nat) : Context (Log A T g) (Resident n m b) :=
  ⟨fun _ => True,fun pair resident => Good addr body home degree pair.2 resident.state.bank⟩

private def pack (a : A) (x : Site g) (cuts : Site g→Cut ℝ) (z : ℝ) (s : NativeColdPhysical.State A T g h)
    (tx : ClosedPhysicalRoot.Book A T × List (WindowExhaustion.Offer A)) : NativeColdPhysical.State A T g h :=
  let f := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
  let snap := tx.1.samples.headD (f,s.store.machine.body.physical)
  let warm := {s.store with machine:={s.store.machine with body:=tx.1,finished:=fun k => k==a || s.store.machine.finished k}}
  ⟨tx.2.foldl (NativeColdOffers.deliver slots) warm,⟨a,⟨snap.1,x,cuts⟩,s.store.machine.body.physical,snap.2⟩::s.samples⟩

def apply (at_ : At v p physical) (x : Site g) (a : A) (z : ℝ) (cuts : Site g→Cut ℝ)
    (cutAt : A→Cut ℝ) (s : NativeColdPhysical.State A T g h) (which : Fin b) (order : TicketOrder T)
    (q : NativeSoftBodyReadyHeap.Heap order) (r : Resident n p.width b) :=
  let step := NativeSoftBodyCursorInstall.observe v p at_ r.cursor
  let stage := NativeSoftBodyGrowingCrossings.visit owners headers dir step r.state
  let out := NativeSoftBodyGrowingService.run addr body home compare src owners headers dir step.cursor loc.ports
    dispatch at_ stage order q which cutAt a z s.store.machine.body
  let tx := out.2.2.2.2
  let bank : Resident n p.width b :=
    ⟨out.1,step.cursor,out.2.1::r.deferred,r.rawReads+out.2.2.1,r.polls+out.2.2.2.1,
      r.seeks+step.probes,r.crossings+(step.visit.limit-step.visit.previous)+(step.visit.previous-step.visit.limit)⟩
  (pack slots loc a x cuts z s (tx.book,tx.offers),bank)

theorem deferred (at_ : At v p physical) (x : Site g) (a : A) (z : ℝ) (cuts : Site g→Cut ℝ)
    (cutAt : A→Cut ℝ) (s : NativeColdPhysical.State A T g h) (which : Fin b) (order : TicketOrder T)
    (q : NativeSoftBodyReadyHeap.Heap order) (r : Resident n p.width b) :
    let next := apply addr body home slots loc compare src owners headers dir dispatch at_ x a z cuts cutAt s which order q r
    let step := NativeSoftBodyCursorInstall.observe v p at_ r.cursor
    let stage := NativeSoftBodyGrowingCrossings.visit owners headers dir step r.state
    let c := stage.bank.shared.carry
    let batch := NativeSoftBodyGrowingHook.feed addr body compare src owners headers dir step.cursor loc.ports at_ c.storage
      stage (c.inbox.pending.get which)
    next.2.deferred=batch.unplaced::r.deferred := rfl

def commit (at_ : At v p physical) (x : Site g) (a : A) (z : ℝ) (cuts : Site g→Cut ℝ)
    (cutAt : A→Cut ℝ) (priced : cutAt=NativePhysicalCalendar.cutsFor loc cuts)
    (s : NativeColdPhysical.State A T g h) (which : Fin b) (order : TicketOrder T)
    (q : NativeSoftBodyReadyHeap.Heap order) (empty : NativeSoftBodyHeapClosure.Empty order q)
    (scope : Scope addr body order (some which))
    (widths : ∀t,degree t=(rows.internal t).length) (ordered : order.entries.toList=rows.tickets)
    (narrow : ∀t,(order.positions t).length≤1) (mono : ∀t,Monotone (loc.ports.adjust t))
    (rooted : ∀t,home (addr.slot t)≤loc.ports.ticketRoot t) :
    Action (context addr body home degree p.width) (log s) log
      (NativeColdPhysical.callback slots loc rows x a cuts (ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next) s) := by
  subst cutAt
  let f := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
  let ref := NativeColdPhysical.callback slots loc rows x a cuts f s
  refine ⟨apply addr body home slots loc compare src owners headers dir dispatch at_ x a z cuts
    (NativePhysicalCalendar.cutsFor loc cuts) s which order q,id,?_⟩
  intro r ready _
  let step := NativeSoftBodyCursorInstall.observe v p at_ r.cursor
  let stage := NativeSoftBodyGrowingCrossings.visit owners headers dir step r.state
  have armed := NativeSoftBodyGrowingCrossings.visited owners headers dir addr body home degree s.store.machine.body step r.state ready
  let out := NativeSoftBodyGrowingService.run addr body home compare src owners headers dir step.cursor loc.ports dispatch
    at_ stage order q which (NativePhysicalCalendar.cutsFor loc cuts) a z s.store.machine.body
  let tx := out.2.2.2.2
  have checked := NativeSoftBodyGrowingService.checked addr body home degree compare src owners headers dir step.cursor loc.ports dispatch
    at_ stage order q empty which scope (NativePhysicalCalendar.cutsFor loc cuts) a z s.store.machine.body armed
    widths ordered narrow mono rooted
  have same : pack slots loc a x cuts z s (tx.book,tx.offers)=ref := congrArg (pack slots loc a x cuts z s) checked.1
  refine ⟨same,?_⟩
  have book := NativePhysicalCalendar.act_book loc rows x a cuts f (NativeColdPhysical.physical s)
  rw [←NativeCappedKeyDrops.callback slots loc rows] at book
  have agree : tx.book=ref.store.machine.body := (congrArg Prod.fst checked.1).trans book.symm
  change Good addr body home degree ref.store.machine.body out.1.bank
  rw [←agree]
  exact checked.2.1

end UndirectedSSSP.NativeSoftBodyGrowingCallback
