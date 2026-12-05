import NativeOrdinarySuccessfulLeases
import NativeOrdinaryWarmOpenings
import NativeOrdinaryFundedCells

/-! The actual due callback for a funded site opens by its original distance.
A reused checkpoint was already affordable at the ticket's left endpoint.
A new checkpoint selects its minimum on that child's physical split span. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPricedAdmissions
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows sites)
open NativeBranchDispatch (atom distance)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
open NativeOrdinaryDistributedSweep (Cache Shared Memo)
open NativeOrdinaryWorldSweep (Acc sweep)
open NativeCappedFenceSweep (Bank)
open NativeColdIntervals (Range Within)
open NativeColdOrder (Item)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1100000
variable {n m h : Nat} (P : Input n m h) (k : Fin (rows P).length)
local notation "r" => entry P k
local notation "ok" => registered P k
local notation "plan" => NativeBranchPieceScan.compile P r ok
local notation "d" => NativeOrdinaryDistributedSweep.driver P r ok
local notation "op" => NativeOrdinaryDistributedSweep.compile P r ok
local notation "H" => NativeBranchPieceAccess.height P (r).1
local notation "M" => Memo P r ok
local notation "f" => NativeOrdinaryExteriorHistory.frame P r ok
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "st" => NativeOrdinaryDistributedHistory.execute P
local notation "view_" => NativeOrdinaryWorldReplay.view P r

local notation "C" => Fin ((r).2.tail.length+1)
local notation "rep" => fun (i : C) => (NativeBranchPieceChildren.anchors P r).get i
local notation "world_" => Shared P × NativeOrdinaryOriginalBook.Book P
local notation "run" => NativeOrdinaryOutputSweep.driver P r ok
local notation "phys" => NativeOrdinaryObservedMiss.Physical P k
local notation "ready_" => NativeOrdinaryObservedMiss.Ready P k
local notation "prefix_" => NativeOrdinaryPublishedLabels.prefix_ P
local notation "ticket_" => NativeOrdinaryTicketDispatch.stream P

theorem laws (j : Nat) (y : Fin n) :
    NativeOrdinaryMissLeases.Laws (run j) (plan).range (fun (w : world_) => phys w.1)
      (fun w => ready_ y (distance P y:ℝ) w.1) := by
  let base := NativeOrdinaryObservedMiss.laws P k j y (distance P y:ℝ)
  exact ⟨⟨fun range bits w p => base.valid.position range bits w.1 p,
    fun range bits w => base.valid.flags range bits w.1⟩,
    fun range bits w mask => base.probe range bits w.1 mask,
    fun i mem w mask => base.visit i mem w.1 mask⟩

def Fits (j : Nat) (i : C) (y : Fin n) (mem : M) :=
  mem.1=i → NativeOrdinaryWarmOpenings.AtMost P r ok j (distance P y:ℝ) mem

theorem fresh (j : Nat) (i : C) (y : Fin n) (own : atom P y=atom P (rep i)) (listed : y∈sites P r)
    (due : (f j).slice.Contains (distance P y:ℝ)) :
    NativeOrdinarySuccessfulLeases.Admitted (run j) (zone:=(plan).range)
      (B:=fun (w : world_) => phys w.1) (W:=fun w => ready_ y (distance P y:ℝ) w.1) (Fits P k j i y) := by
  intro range bits w mask inside affordable bank idle p hit who
  change p.index=i at who
  let x := NativeSplitRuns.handle (NativeBranchPieceBanks.indices P (r).1 y)
  obtain ⟨named,position⟩ := NativeOrdinaryFundedCells.address P k i y own
  have fit := (laws P k j y).valid.position range bits w p hit
  rw [←who] at position
  have within_ : NativeColdIntervals.Includes range x := ⟨fit.1.trans position.1,position.2.trans fit.2⟩
  have cheap := NativeOrdinaryFundedCells.selected P k j range bits (view_ w.1) mask bank idle y listed due x named
    within_ affordable.2.2 p hit
  have req := NativeOrdinaryRetiringCalls.pivot P r ok j range bits w.1 p hit
  refine ⟨req,p.key,cheap,?_⟩
  have hit_ : (NativeColdForce.step (plan).slots #[] (plan).gaps (plan).child (f j) range bits (view_ w.1)).pivot=some p := hit
  rw [NativeColdForce.chosen,NativeOrdinaryFundedCells.regular P k j y listed due] at hit_
  have normal : (NativeColdPivot.step (plan).slots (plan).gaps (plan).child (f j) range bits (view_ w.1)).pivot=some p := by simpa using hit_
  rw [NativeColdOrder.selected] at normal
  have cell := (NativeColdPivot.found (plan).slots (plan).child (f j) range bits (view_ w.1) _ normal).2.2.2.1
  change NativeOrdinaryReceiptBarrier.Bounded P r ok p.index p.key (f j).slice.lower
    (((NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r ok) p.index).openAt p.key).resident)
  rw [NativeOrdinaryOnlineService.direct_at]
  exact NativeOrdinaryReceiptBarrier.opened P r ok p.index j p.key cell

theorem actual (past rest : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::rest=ticket_)
    (i : C) (y : Fin n) (own : atom P y=atom P (rep i)) (listed : y∈sites P r)
    (due : (f (a.val-(offsets P).get k)).slice.Contains (distance P y:ℝ))
    (funded : (view_ (st past).shared).store.machine.key y≤(distance P y:ℝ)) :
    let j := a.val-(offsets P).get k
    let q := prefix_ past
    ∀c∈NativeOrdinaryPublishedLabels.calls P r ok j (q.caches.read k) q.shared,Fits P k j i y c.memo := by
  let j := a.val-(offsets P).get k
  let q := prefix_ past
  let cache := q.caches.read k
  let base : Acc world_ M H (r).2.tail.length := ⟨q.shared,cache.opened,[],0,0,0,0⟩
  have regular := NativeOrdinaryWarmOpenings.actual P past ((a,k.val)::rest) ticket k
  have index := (NativeOrdinaryRetiringCalls.ordinal P past rest a k ticket).1
  rw [index,←NativeOrdinaryRetirementOrder.prefix P past] at regular
  have leased := NativeOrdinaryCurrentLeases.history P past k
  have vacant := NativeOrdinaryWorldVacancy.current P past
  rw [←NativeOrdinaryRetirementOrder.prefix P past] at leased vacant funded
  obtain ⟨mask,bank,sorted,bounded,live⟩ := leased
  have scope (item : Item M H (r).2.tail.length) (mem : item∈cache.items) :
      Within (plan).range (NativeCappedFenceSweep.area (plan).child item) :=
    ⟨(bounded item mem).1,Nat.lt_succ_iff.mp (bounded item mem).2⟩
  have ready : ready_ y (distance P y:ℝ) q.shared.1 :=
    ⟨(NativeOrdinaryRetainedInbox.current P past).1,vacant,funded⟩
  have warm (idx : C) (m : M) (mem : Item.hot idx m∈cache.items) : Fits P k j i y m := by
    intro _
    obtain ⟨req,lo,price,before⟩ := regular idx m mem
    exact ⟨req,lo,price.trans ((NativeBranchPieceScan.contains plan _ _).mp due).1,before⟩
  exact NativeOrdinarySuccessfulLeases.swept (run j) (laws P k j y) (Fits P k j i y)
    (fresh P k j i y own listed due) cache.items base mask sorted scope
    (fun z mem => (NativeCappedFenceSweep.cold ..).mp (live _ mem)) bank ready warm

end UndirectedSSSP.NativeOrdinaryPricedAdmissions
