import NativeSoftBodyLocalWires
import NativeSoftBodyKernelSelector

/-! One complete original physical callback with a population-sized native
bank. The scalar transaction consumes the same global carry updated by the
local donor releases. A missing physical body wire still closes this same
transaction directly from its inbox. -/

noncomputable section
set_option maxHeartbeats 3000000
namespace UndirectedSSSP.NativeSoftBodyLocalDriver
open scoped NNReal
open NativeCappedAuxSweep (Action log)
open NativeSoftBodyLocalPool (Good dimensions)
open NativeSoftBodyLocalTemplates (Body)
open NativeSoftBodyGrowingCallback (pack)
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyFrontierTransaction (Scope)
open IndexedPassiveRetirement (Addressing TicketOrder)
open NativeColdOffers (Handles)
open NativeCuts (Cut)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
open MarkTree (Site)
open ClosedPhysicalRoot (Book)
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pt : T→V} {g : MarkTree.Tree ℝ}
variable (addr : Addressing T n) (owner : Fin n→Option (Fin b)) (home : Fin n→Nat) (degree : T→Nat)
variable (registered : List T) (slots : Handles A h) (loc : NativePhysicalCalendar.Addressing A T g)
variable (plans : Vector (Body n g) b)
local notation "S" => NativeSoftBodyLocalPool.Pool n (dimensions plans)
local notation "valid_" => fun book (pool : S) => Good addr owner home degree registered loc.ports.root book pool.current
local notation "ctx" => NativeSoftBodyLocalPool.context addr owner home degree registered loc.ports.root (dimensions plans)
variable {rows : GraphRows G pt} (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows ra rr)
variable (order : TicketOrder T) (q : NativeSoftBodyReadyHeap.Heap order)
variable (empty : NativeSoftBodyHeapClosure.Empty order q) (widths : ∀t,degree t=(rows.internal t).length)
variable (ordered : order.entries.toList=rows.tickets) (narrow : ∀t,(order.positions t).length≤1)
variable (mono : ∀t,Monotone (loc.ports.adjust t)) (subset : ∀t∈order.entries.toList,t∈registered)
variable (rooted : ∀t,home (addr.slot t)≤loc.ports.ticketRoot t)
variable (x : Site g) (a : A) (z : ℝ) (cuts : Site g→Cut ℝ) (cutAt : A→Cut ℝ)
variable (priced : cutAt=NativePhysicalCalendar.cutsFor loc cuts) (s : NativeColdPhysical.State A T g h)
local notation "before_" => s.store.machine.body
local notation "work" => ClosedPhysicalRoot.work loc.ports rows cutAt a z (before_)
local notation "callback" => NativeColdPhysical.callback slots loc rows x a cuts (ClosedPhysicalRoot.event loc.ports a z (before_).next) s

structure Receipt (U A T : Type) where
  book : Book A T
  offers : List (WindowExhaustion.Offer A)
  state : U

include priced in
private def act (exec : S→Receipt (S) A T)
    (law : ∀old,(valid_) (before_) old → let answer := exec old
      (answer.book,answer.offers)=(work) ∧ (valid_) answer.book answer.state) :
    Action (ctx) (log s) log (callback) := by
  subst cutAt
  let f := ClosedPhysicalRoot.event loc.ports a z (before_).next
  let ref := NativeColdPhysical.callback slots loc rows x a cuts f s
  refine ⟨(fun old =>
    let next := exec old
    (pack slots loc a x cuts z s (next.book,next.offers),next.state)),id,?_⟩
  intro old good _
  let ans := exec old
  obtain ⟨same,ready⟩ := law old good
  have eq : pack slots loc a x cuts z s (ans.book,ans.offers)=ref := congrArg (pack slots loc a x cuts z s) same
  have book_ := NativePhysicalCalendar.act_book loc rows x a cuts f (NativeColdPhysical.physical s)
  rw [←NativeCappedKeyDrops.callback slots loc rows] at book_
  have later : ans.book=ref.store.machine.body := (congrArg Prod.fst same).trans book_.symm
  exact ⟨eq,later ▸ ready⟩

include empty widths ordered narrow mono subset rooted priced in
def plain (body : Option (Fin b)) (scoped : Scope addr owner order body) :
    Action (ctx) (log s) log (callback) := by
  let go (pool : S) :=
    let served := NativeSoftBodyCurrentInbox.run addr owner home order body q cutAt a z (before_) dispatch pool.current
    (⟨served.tx.book,served.tx.offers,NativeSoftBodyLocalPool.raw pool served.retained served.rowReads served.journalReads rfl⟩ : Receipt (S) A T)
  apply act addr owner home degree registered slots loc plans x a z cuts cutAt priced s go
  intro pool good
  have served := NativeSoftBodyCurrentInbox.checked addr owner home degree order body q cutAt a z (before_) dispatch empty widths
    ordered narrow mono registered pool.current good.valid good.current scoped subset rooted
  exact ⟨served.1,served.2.1,served.2.2.1,⟨served.2.2.2.1.trans good.parked.1,served.2.2.2.2.1.trans good.parked.2⟩⟩

variable (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index) (owners : Array Nat)
variable (headers : NativeSoftBodyWarmProgram.Page room) {physical : NativeColdGeometry.View A none g}
variable (idx : NativeSoftBodyLocalNumbers.Index n)

include empty widths ordered narrow mono subset rooted priced in
def native (j : Fin b) (at_ : At (plans.get j).plan.view (plans.get j).plan.spine physical)
    (edges : List NativeSoftBodyLightDirectory.Edge) (scoped : Scope addr owner order (some j)) :
    Action (ctx) (log s) log (callback) := by
  let enter (pool : S) := NativeSoftBodyLocalVisit.run compare src owners headers (plans.get j) idx addr loc.ports owner at_ edges
    (pool.rows.get j) pool.current j
  let go (pool : S) :=
    let out := enter pool
    let served := NativeSoftBodyCurrentInbox.run addr owner home order (some j) q cutAt a z (before_) dispatch out.2
    let next := NativeSoftBodyLocalPool.record pool j out.1 served.retained served.rowReads served.journalReads rfl
    (⟨served.tx.book,served.tx.offers,next⟩ : Receipt (S) A T)
  apply act addr owner home degree registered slots loc plans x a z cuts cutAt priced s go
  intro pool good
  let P := Good addr owner home degree registered loc.ports.root (before_)
  have ready : P (enter pool).2 := (NativeSoftBodyLocalVisit.advanced compare src owners headers (plans.get j) idx addr loc.ports
    owner at_ edges (pool.rows.get j) pool.current j P (NativeSoftBodyLocalPool.noted addr owner home degree registered loc.ports.root (before_)) good).1
  have served := NativeSoftBodyCurrentInbox.checked addr owner home degree order (some j) q cutAt a z (before_) dispatch empty widths
    ordered narrow mono registered (enter pool).2 ready.valid ready.current scoped subset rooted
  exact ⟨served.1,served.2.1,served.2.2.1,⟨served.2.2.2.1.trans ready.parked.1,served.2.2.2.2.1.trans ready.parked.2⟩⟩

end UndirectedSSSP.NativeSoftBodyLocalDriver
