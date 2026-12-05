import NativeOrdinaryPacketIdleInit
import NativeOrdinaryDistributedWaiting
import NativeCappedFenceFrame

/-! A real packet visit replays its own observed callbacks, all of which
only decrease keys in the exterior physical store. The resulting ordered
cold list owns actual split components in the updated store. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPhysicalLeases
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchPieces (Piece)
open NativeOrdinaryWorldBanks (Physical Banks)
open NativeOrdinaryDistributedSweep (Cache Memo Shared)
open NativeOrdinaryDistributedAgenda (entry registered)
open NativeOrdinaryWorldReplay (view callbacks)
open NativeSplitBlocks (Index)
open NativeColdOrder (Item)
open NativeCappedFenceSweep (Bank Good Inside Following area)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m h : Nat} (P : Input n m h)

theorem mail (ds : List (NativeOrdinaryMailbox.Deposit P)) (b : Banks P) (a : Piece P)
    (mask : Index (NativeBranchPieceAccess.height P a)→Prop)
    (ready : Bank (NativeBranchPieceAccess.handles P a) (b.read a) mask) :
    Bank (NativeBranchPieceAccess.handles P a)
      ((ds.foldl (fun bins z => NativeOrdinaryWorldBanks.offer P z bins) b).read a) mask := by
  induction ds generalizing b with
  | nil => exact ready
  | cons z zs ih =>
    apply ih
    by_cases same : NativeBranchPieces.piece P z.head=a
    · subst a
      rw [NativeOrdinaryWorldBanks.decreased]
      exact NativeColdOffers.current _ _ _ ready.1 ready.2
    · rw [NativeOrdinaryWorldBanks.apart _ _ _ _ same]
      exact ready

variable (r : Packet P) (saved : r∈rows P)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "H" => NativeBranchPieceAccess.height P r.1
local notation "k" => r.2.tail.length
local notation "M" => Memo P r saved
local notation "cb" => callbacks P r saved
local notation "op" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "d" => NativeOrdinaryDistributedSweep.driver P r saved
local notation "events" => NativeOrdinaryDistributedCalls.calls P r saved

def empty (h k : Nat) (M : Type) : NativeCappedFenceSweep.Needs h k M := ⟨fun _ _ => [],fun _ _ => True⟩
local notation "need" => empty H k M
local notation "within_" => Inside (plan).range.first.val ((plan).range.last.val+1)
local notation "scope_" => fun (item : Item M H k) => area (plan).child item

def Leases (old : Cache P r saved) (w : Shared P) := ∃mask,
  Bank (plan).slots (view P r w) mask ∧
  old.items.Pairwise (fun x y => Following (scope_ x) (scope_ y)) ∧
  (∀x∈old.items,within_ (scope_ x)) ∧ ∀x∈old.items,Good (plan).child need mask x

private theorem kept (j : Nat) (log : List (NativeOrdinaryWorldCalls.Call (Shared P) M k))
    (i : Fin (k+1)) (m : M) (s : Physical P r.1) (mask : Index H→Prop)
    (ready : Bank (plan).slots s mask) : Bank (plan).slots (((cb j log).visit i m s).1) mask := by
  classical
  have tape : (plan).slots=NativeBranchPieceAccess.handles P r.1 :=
    NativeOrdinaryWorldBanks.prepared (NativeBranchPieceAccess.handles P) r.1
  dsimp only [callbacks]
  split
  · exact ready
  · split
    · rename_i eq
      rw [eq,tape] at ready
      rw [tape]
      exact mail P _ _ _ mask ready
    · exact ready

private theorem localLaw (j : Nat) (log : List (NativeOrdinaryWorldCalls.Call (Shared P) M k)) :
    NativeCappedFenceFrame.Local (plan).slots (plan).child need (frame j) (cb j log) := by
  have visit (i : Fin (k+1)) (m : M) (s : Physical P r.1) (mask : Index H→Prop)
      (ready : Bank (plan).slots s mask) :
      NativeCappedFenceSweep.Visit (plan).slots (plan).child need (cb j log) i m s mask := by
    refine ⟨mask,kept P r saved j log i m s mask ready,fun _ _ h => h,?_⟩
    intro ret _
    exact ⟨trivial,fun _ h => (List.not_mem_nil h).elim⟩
  exact ⟨fun p s mask bank _ => visit _ _ s mask bank,fun i m s mask bank _ => visit i m s mask bank⟩

theorem tick (j : Nat) (old : Cache P r saved) (w : Shared P)
    (unique : NativeOrdinaryDistributedWaiting.once P r saved j old w) (leases : Leases P r saved old w) :
    Leases P r saved ((op).tick j old w).1 ((op).tick j old w).2 := by
  obtain ⟨mask,bank,sorted,bounded,live⟩ := leases
  let log := events j old w
  let local_ := NativeCappedSweep.frame (NativeColdForce.step (plan).slots #[] (plan).gaps (plan).child (frame j))
    (plan).child (cb j log) old.items old.opened (view P r w)
  let began : NativeOrdinaryWorldSweep.Acc (Shared P) M H k := ⟨w,old.opened,[],0,0,0,0⟩
  let done_ := NativeOrdinaryWorldSweep.sweep (d j) old.items began
  have proj := NativeOrdinaryWorldReplay.exact_ P r saved j old w unique
  change NativeOrdinaryWorldProjection.project (view P r) done_=NativeOrdinaryWorldSweep.lift local_.1 at proj
  have items : done_.reverse.reverse=local_.2 := congrArg (fun acc => acc.reverse.reverse) proj
  have phys : view P r done_.state=local_.1.state := congrArg (·.state) proj
  let acc : NativeColdOrder.Acc (Fin n) (Fin n) (.vertex false) H k M := ⟨view P r w,old.opened,[],0,0,0,0⟩
  obtain ⟨next,out,walk⟩ := NativeCappedFenceFrame.sweep (plan).slots #[] (plan).gaps (plan).child need (frame j)
    (cb j log) (localLaw P r saved j log) old.items (plan).range.first.val ((plan).range.last.val+1) acc mask bank sorted bounded live
  have ret : local_.1.reverse=out.reverse := by simpa only [List.append_nil] using walk.records
  have names : done_.reverse.reverse=out := items.trans (by
    change local_.1.reverse.reverse=out
    rw [ret,List.reverse_reverse])
  refine ⟨next,?_,?_,?_,?_⟩
  · change Bank (plan).slots ((done_.state.banks.write r.1 (NativeColdProgram.fee (done_.state.banks.read r.1) _)).read r.1) next
    rw [NativeOrdinaryWorldBanks.written]
    change Bank (plan).slots (view P r done_.state) next
    rw [phys]
    exact walk.bank
  · change done_.reverse.reverse.Pairwise _
    rw [names]
    exact walk.sorted
  · change ∀x∈done_.reverse.reverse,_
    rw [names]
    exact walk.bounded
  · change ∀x∈done_.reverse.reverse,_
    rw [names]
    exact walk.good

theorem initial (i : Fin (rows P).length) :
    Leases P (entry P i) (registered P i) (NativeOrdinaryDistributedSweep.compile P (entry P i) (registered P i)).fresh
      (NativeOrdinaryDistributedSweep.boot P) := by
  let t := entry P i
  let p := NativeBranchPieceScan.compile P t (registered P i)
  obtain ⟨mask,bank,span⟩ := NativeOrdinaryPacketIdleInit.initial P t (registered P i)
  have tape : p.slots=NativeBranchPieceAccess.handles P t.1 :=
    NativeOrdinaryWorldBanks.prepared (NativeBranchPieceAccess.handles P) t.1
  rw [NativeOrdinarySlotOwners.span P i] at span
  refine ⟨mask,?_,by simp [NativeOrdinaryDistributedSweep.compile,NativeBranchPieceScan.fresh],?_,?_⟩
  · rw [show (NativeBranchPieceScan.compile P (entry P i) (registered P i)).slots=p.slots from rfl,tape]
    exact mail P _ _ _ mask bank
  · intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨le_rfl,Nat.lt_succ_self _⟩
  · intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact (NativeCappedFenceSweep.cold ..).mpr span

end UndirectedSSSP.NativeOrdinaryPhysicalLeases
