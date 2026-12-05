import NativeOrdinaryMissLeases
import NativeOrdinaryCurrentLeases
import NativeOrdinaryRetainedInbox
import NativeOrdinaryWorldVacancy

/-! Each cold range returned by a real due ticket has an actual failed
query whose selected bank, mask, vacant flags, key bounds, and pre-probe
opening bits all belong to that same intermediate world. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryObservedMiss
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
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

def Physical (w : Shared P) (mask : NativeSplitBlocks.Index H→Prop) := Bank (plan).slots (view_ w) mask
def Ready (x : Fin n) (limit : ℝ) (w : Shared P) := NativeOrdinaryWorldHandles.Valid P w ∧
  NativeOrdinaryWorldVacancy.Unused P w.banks ∧ (view_ w).store.machine.key x≤limit

theorem laws (j : Nat) (x : Fin n) (limit : ℝ) :
    NativeOrdinaryMissLeases.Laws (d j) (plan).range (Physical P k) (Ready P k x limit) := by
  constructor
  · exact NativeOrdinaryDistributedProbeLedger.valid P r ok j
  · intro range bits w mask inside old bank
    let out := NativeColdForce.step (plan).slots #[] (plan).gaps (plan).child (f j) range bits (view_ w)
    have preserved := NativeOrdinaryWorldHandles.probe P k j range (by rw [NativeOrdinarySlotOwners.span P k];exact inside)
      bits w old.1
    have free := NativeOrdinaryWorldVacancy.probe P r ok j range bits w old.2.1
    have drop := NativeCappedKeyDrops.step (plan).slots (plan).gaps (plan).child (f j) #[] range bits (view_ w)
    have changed : view_ (((d j).probe range bits w).1)=out.physical := NativeOrdinaryWorldBanks.written _ _ _
    refine ⟨⟨preserved,free,?_⟩,?_⟩
    · rw [changed]
      exact (drop.keys x).trans old.2.2
    · unfold Physical
      rw [changed]
      exact NativeCappedPartitionStep.formed (plan).slots #[] (plan).gaps (plan).child (f j) range bits (view_ w) bank.1 bank.2
  · intro i m w mask old bank
    have tape := NativeOrdinaryFinalProbe.tape P k
    have preserved := NativeOrdinaryWorldHandles.visit P k j i m w old.1
    have free := NativeOrdinaryWorldVacancy.visit P r ok j i m w old.2.1
    have drop : NativeOrdinaryWorldEffects.Drops P w.banks (((d j).visit i m w).1.banks) :=
      NativeOrdinaryWorldEffects.deposits P _ _
    refine ⟨⟨preserved,free,((drop (r).1).1 x).trans old.2.2⟩,?_⟩
    unfold Physical at bank ⊢
    rw [tape] at bank ⊢
    exact NativeOrdinaryPhysicalLeases.mail P _ _ _ mask bank

theorem actual (past : List (A×Nat)) (a : A) (x : Fin n) (limit : ℝ)
    (affordable : (view_ (st past).shared).store.machine.key x≤limit) :
    let s := st past
    let j := a.val-(offsets P).get k
    let out := (op).tick j (s.caches.read k) s.shared
    ∀q,Item.cold q∈out.1.items → ∃w bits mask,Ready P k x limit w ∧ Physical P k w mask ∧
      NativeCappedPartitionStep.Idle mask q ∧ ((d j).probe q bits w).2.2=none ∧ ∀i,bits.get i=true→out.1.opened.get i=true := by
  let s := st past
  let cache := s.caches.read k
  let j := a.val-(offsets P).get k
  let base : Acc (Shared P) M H (r).2.tail.length := ⟨s.shared,cache.opened,[],0,0,0,0⟩
  have start : NativeOrdinaryWorldHandles.Valid P s.shared := by
    change NativeOrdinaryWorldHandles.Valid P (st past).shared
    rw [←NativeOrdinaryRetirementOrder.prefix P past]
    exact (NativeOrdinaryRetainedInbox.current P past).1
  have initial : NativeOrdinaryMissLeases.Known (d j) (Physical P k) (Ready P k x limit) base :=
    ⟨⟨start,NativeOrdinaryWorldVacancy.current P past,affordable⟩,fun _ empty => by cases empty⟩
  obtain ⟨mask,bank,sorted,bounded,live⟩ := NativeOrdinaryCurrentLeases.history P past k
  have scope (item : Item M H (r).2.tail.length) (mem : item∈cache.items) :
      Within (plan).range (NativeCappedFenceSweep.area (plan).child item) :=
    ⟨(bounded item mem).1,Nat.lt_succ_iff.mp (bounded item mem).2⟩
  have done_ := NativeOrdinaryMissLeases.swept (d j) (laws P k j x limit) cache.items base mask sorted scope
    (fun q mem => (NativeCappedFenceSweep.cold ..).mp (live _ mem)) bank initial
  change ∀q,Item.cold q∈(sweep (d j) cache.items base).reverse.reverse → _
  intro q stayed
  exact done_.misses q (List.mem_reverse.mp stayed)

end UndirectedSSSP.NativeOrdinaryObservedMiss
