import NativeOrdinarySlotOwners
import NativeOrdinaryFenceHistory
import NativeOrdinaryHandlePrices

/-! The actual selected handle belongs to the selected atom and its outer key covers its original distance. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryOuterLaunch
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

theorem cap (x : Fin n) (i : C) (which : owner i x) : cost x<(plan).cap := by
  apply NativeOrdinaryHandlePrices.cap P r ok
  let rep := (kids).get i
  have listed : rep∈(r).2.sites := List.get_mem (r).2.sites (⟨i.val,i.isLt⟩ : Fin (r).2.sites.length)
  exact List.mem_flatMap.mpr ⟨rep,listed,(NativeBareComponents.group_at ..).mpr which⟩

private theorem force_at (j : Nat) (request : NativeColdIntervals.Range H)
    (bits : Vector Bool ((r).2.tail.length+1)) (state : state_) (p : pivot_)
    (found : NativeColdForce.next slots #[] work (frame j) request bits state=some p) :
    p.leaf=request.first := by
  let x := NativeColdForce.head ((work).bounds.get 0).first ((#[] : Array (NativeSplitBlocks.Index H))[(work).sentinel]?.getD request.first) request
  have first : x=request.first := by simp [x,NativeColdForce.head]
  unfold NativeColdForce.next at found
  change (do let a ← (slots).names.get x
             let i ← NativeColdPivot.child work x
             if state.store.machine.finished a || bits.get i || !(NativeColdPivot.inside request ((work).bounds.get i))
               then none else some (⟨i,x,a,(frame j).cap⟩ : pivot_))=some p at found
  cases who : (slots).names.get x with
  | none => simp [who] at found
  | some a =>
    cases choice : NativeColdPivot.child work x with
    | none => simp [choice,who] at found
    | some i =>
      simp only [who,choice,bind,Option.bind_some] at found
      split at found
      · contradiction
      · obtain rfl := Option.some.inj found
        exact first

theorem selected (j : Nat) (request : NativeColdIntervals.Range H) (within : Within area request)
    (bits : Vector Bool ((r).2.tail.length+1)) (state : state_)
    (mask : NativeSplitBlocks.Index H→Prop) (sync : NativeCappedFenceSweep.Bank slots state mask)
    (bounds : NativeOrdinaryPacketFences.Sealed area mask)
    (lower : ∀x,cost x≤state.store.machine.key x) (p : pivot_)
    (hit : (NativeColdForce.step slots #[] gaps work (frame j) request bits state).pivot=some p) :
    owner p.index p.handle ∧ cost p.handle≤p.key := by
  rw [NativeColdForce.chosen] at hit
  cases normal : (NativeColdPivot.step slots gaps work (frame j) request bits state).pivot with
  | some q =>
    obtain rfl := Option.some.inj (by simpa [normal] using hit : some q=some p)
    rw [NativeColdOrder.selected] at normal
    let got := (NativeSplitBank.query 3 H state.store.bank request.first request.last).state
    obtain ⟨leaf,name,_,_,_,cached,_⟩ := NativeColdPivot.found slots work (frame j) request bits state got normal
    have inside := NativeOrdinaryPacketFences.query 3 state.store.bank mask sync.2 area request within bounds
    change NativeColdIntervals.Includes area got.1 at inside
    rw [←leaf] at inside
    exact ⟨NativeOrdinarySlotOwners.cached P k q.leaf q.handle q.index inside name cached,
      (lower _).trans_eq (NativeOrdinaryQueryReceipts.quote slots state work (frame j) request bits q sync.1 normal)⟩
  | none =>
    cases last : NativeColdForce.finalCell (frame j) with
    | false => simp [normal,last] at hit
    | true =>
      have force_ : NativeColdForce.next slots #[] work (frame j) request bits state=some p := by simpa [normal,last] using hit
      obtain ⟨key,name,cached,_⟩ := NativeColdForce.offered slots #[] work (frame j) request bits state force_
      have where_ := force_at P k j request bits state p force_
      have inside : NativeColdIntervals.Includes area p.leaf := by
        rw [where_]
        exact ⟨within.1,request.ordered.trans within.2⟩
      have owns := NativeOrdinarySlotOwners.cached P k p.leaf p.handle p.index inside name cached
      exact ⟨owns,(cap P k p.handle p.index owns).le.trans_eq key.symm⟩

end UndirectedSSSP.NativeOrdinaryOuterLaunch
