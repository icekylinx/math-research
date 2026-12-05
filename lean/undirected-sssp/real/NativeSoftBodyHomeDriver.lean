import NativeSoftBodyChildStack
import NativeSoftBodyHomePool

/-! Dispatch the original callback exactly once. Projected body sites feed
the physical growing donor. Missing optional projections still use the same
root-local inbox, physical closure, external writer and coverage rule. -/

noncomputable section
set_option maxHeartbeats 2700000
namespace UndirectedSSSP.NativeSoftBodyHomeDriver
open scoped NNReal
open NativeCappedAuxSweep (Action log)
open NativeSoftBodyHomePool (Good)
open NativeSoftBodyGrowingCallback (Resident pack)
open NativeSoftBodyGrowingDirectory (Plan)
open NativeSoftBodyGrowingBodies (width)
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
variable (plans : Vector (Plan n g) b)
local notation "S" => NativeSoftBodyHomePool.State n (width plans)
local notation "valid_" => Good addr owner home degree registered loc.ports.root
local notation "ctx" => NativeSoftBodyHomePool.context addr owner home degree registered loc.ports.root (width plans)
variable {rows : GraphRows G pt} (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows ra rr)
variable (order : TicketOrder T) (q : NativeSoftBodyReadyHeap.Heap order)
variable (empty : NativeSoftBodyHeapClosure.Empty order q) (widths : ∀t,degree t=(rows.internal t).length)
variable (ordered : order.entries.toList=rows.tickets) (narrow : ∀t,(order.positions t).length≤1)
variable (mono : ∀t,Monotone (loc.ports.adjust t)) (subset : ∀t∈order.entries.toList,t∈registered)
variable (rooted : ∀t,home (addr.slot t)≤loc.ports.ticketRoot t)
variable (cur : Fin r) (date : cur.val=loc.ports.root)
variable (tab : Vector (List (NativeSoftBodyHomeCalendar.Event n)) b)
variable (compiled : tab=NativeSoftBodyHomeDirectory.rows owner home cur (NativeSoftBodyHomeDirectory.table addr home r registered))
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

include empty widths ordered narrow mono subset rooted date compiled priced in
def plain (body : Option (Fin b)) (scoped : Scope addr owner order body) :
    Action (ctx) (log s) log (callback) := by
  let go (old : S) :=
    let out := NativeSoftBodyHomeService.run addr owner home order body q cutAt a z (before_) dispatch tab old.pool.current
    (⟨out.tx.book,out.tx.offers,NativeSoftBodyHomePool.raw old out.retained out.rowReads out.journalReads⟩ : Receipt (S) A T)
  apply act addr owner home degree registered slots loc plans x a z cuts cutAt priced s go
  intro old good
  have served := NativeSoftBodyHomeService.checked addr owner home degree order body q cutAt a z (before_) dispatch empty widths
    ordered narrow mono registered old.pool.current good.banks.observed good.past scoped subset rooted cur date
  rw [←compiled] at served
  exact ⟨served.1,NativeSoftBodyHomePool.raw_valid addr owner home degree registered loc.ports.root old _ _ _ (before_) _ good
    served.2.1 served.2.2.1 ⟨served.2.2.2.1.trans good.parked.1,served.2.2.2.2.1.trans good.parked.2⟩⟩

variable (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index) (owners : Array Nat)
variable (headers : NativeSoftBodyWarmProgram.Page room) {physical : NativeColdGeometry.View A none g}

include empty widths ordered narrow mono subset rooted date compiled priced in
def native (j : Fin b) (at_ : At (plans.get j).view (plans.get j).spine physical)
    (edges : List NativeSoftBodyLightDirectory.Edge) (scoped : Scope addr owner order (some j)) :
    Action (ctx) (log s) log (callback) := by
  let t := plans.get j
  let go (old : S) :=
    let r := NativeSoftBodyGrowingPool.active old.pool j
    let step := NativeSoftBodyCursorInstall.observe t.view t.spine at_ r.cursor
    let itinerary := NativeSoftBodyChildItinerary.onFrame edges t.bands owners at_
    let stamped := NativeSoftBodyChildStack.observe owner owners headers t.directory r.cursor compare itinerary at_.address.exit r.state
    let stage := NativeSoftBodyChildExpiry.visit owner owners headers t.directory step stamped
    let out := NativeSoftBodyHomeNative.run addr owner home compare src owners headers t.directory step.cursor loc.ports dispatch
      at_ stage order q j cutAt a z (before_) tab
    let served := out.2.2.2.2
    let after_ : Resident n (width plans j) b :=
      ⟨out.1,step.cursor,out.2.1::r.deferred,r.rawReads+out.2.2.1,r.polls+out.2.2.2.1,r.seeks+step.probes,
        r.crossings+(step.visit.limit-step.visit.previous)+(step.visit.previous-step.visit.limit)⟩
    (⟨served.tx.book,served.tx.offers,NativeSoftBodyHomePool.install j old after_ served.rowReads served.journalReads⟩ : Receipt (S) A T)
  apply act addr owner home degree registered slots loc plans x a z cuts cutAt priced s go
  intro old good
  let r := NativeSoftBodyGrowingPool.active old.pool j
  let step := NativeSoftBodyCursorInstall.observe t.view t.spine at_ r.cursor
  let itinerary := NativeSoftBodyChildItinerary.onFrame edges t.bands owners at_
  let stamped := NativeSoftBodyChildStack.observe owner owners headers t.directory r.cursor compare itinerary at_.address.exit r.state
  let stage := NativeSoftBodyChildExpiry.visit owner owners headers t.directory step stamped
  let live := NativeSoftBodyHomeNative.lifetime addr owner home degree (before_) registered loc.ports.root
  have prior := NativeSoftBodyChildStack.observed owner owners headers t.directory r.cursor compare addr home degree (before_) live
    itinerary at_.address.exit r.state ⟨good.banks.locals j,good.banks.held j,good.banks.observed⟩
    ⟨good.banks.observed,good.past,good.parked⟩
  have stocked := NativeSoftBodyChildExpiry.visited owner owners headers t.directory addr home degree (before_) live step stamped prior.1 prior.2
  have local_ := stocked.1
  have later := stocked.2.2.1
  have quiet := stocked.2.2.2
  have served := NativeSoftBodyHomeNative.checked addr owner home degree compare src owners headers t.directory step.cursor loc.ports
    dispatch at_ stage order q empty j scoped cutAt a z (before_) local_ registered later quiet widths ordered subset narrow mono rooted cur date
  rw [←compiled] at served
  exact ⟨served.1,NativeSoftBodyHomePool.installed addr owner home degree registered loc.ports.root j old _ _ _ (before_) _ good
    served.2.1 served.2.2.1⟩

end UndirectedSSSP.NativeSoftBodyHomeDriver
