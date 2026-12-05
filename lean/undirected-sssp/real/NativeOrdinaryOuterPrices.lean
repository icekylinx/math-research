import NativeOrdinaryOuterLaunch
import NativeOrdinaryPivotContinuation

/-! The actual exterior probe preserves ambient original-distance lower bounds across both kinds of pivot. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryOuterPrices
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryDistributedAgenda (entry registered)
open NativeBranchPieceBanks (contents indices)
open NativeOrdinaryPieceLayout (block)
open NativeOrdinaryPieceGeometry (bands)
open NativeBranchDispatch (atom)
open NativeColdIntervals (Within)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 600000
variable {n m h : Nat} (P : Input n m h) (k : Fin (rows P).length)
local notation "r" => entry P k
local notation "ok" => registered P k
local notation "plan" => NativeBranchPieceScan.compile P r ok
local notation "band" => bands P r ok
local notation "kids" => NativeBranchPieceChildren.anchors P r
local notation "C" => Fin (r.2.tail.length+1)
local notation "H" => NativeBranchPieceAccess.height P r.1


local notation "extents" => NativeBranchPieceAccess.region P
local notation "area" => NativeOrdinaryWorldBanks.scope P extents r


local notation "cost" => fun x => (NativeBranchDispatch.distance P x:ℝ)
local notation "work" => (plan).child
local notation "slots" => (plan).slots
local notation "gaps" => (plan).gaps
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r ok
local notation "state_" => NativeOrdinaryWorldBanks.Physical P (r).1
local notation "pivot_" => NativeColdPivot.Pivot (Fin n) H (r).2.tail.length
local notation "owner" => fun (i : C) x => atom P x=atom P ((kids).get i)

theorem preserved (j : Nat) (request : NativeColdIntervals.Range H) (within : Within area request)
    (bits : Vector Bool ((r).2.tail.length+1)) (state : state_)
    (mask : NativeSplitBlocks.Index H→Prop) (sync : NativeCappedFenceSweep.Bank slots state mask)
    (bounds : NativeOrdinaryPacketFences.Sealed area mask)
    (old : NativeOrdinaryHandlePivot.Lower cost state) :
    NativeOrdinaryHandlePivot.Lower cost
      (NativeColdForce.step slots #[] gaps work (frame j) request bits state).physical := by
  refine NativeOrdinaryPivotContinuation.lower slots #[] gaps work owner cost ?_ ?_ (frame j) request bits state old
    (fun p h => NativeOrdinaryOuterLaunch.selected P k j request within bits state mask sync bounds old p h)
  · intro a b leg
    simpa [NativeClockGaps.Anchors.time,NativeBranchPieceChildren.points] using
      leg.transport P.source (NativeBranchDispatch.distance P) (NativeBranchDispatch.exact P)
  · intro i a owns
    exact ⟨NativeBranchPieceChildren.leg P a ((kids).get i),NativeBranchPieceChildren.diameter P r i a owns⟩

end UndirectedSSSP.NativeOrdinaryOuterPrices
