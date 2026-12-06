import NativeOrdinaryWorldReplay
import NativeOrdinaryCappedPartition

/-! The actual shared dispatcher preserves a partition of each packet's
remaining physical intervals and cannot increase their waiting balance
within a ticket. The balance uses the keys and opened vector of the
same shared execution, including all callback deposits. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDistributedWaiting
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryDistributedSweep (Shared Memo Cache)
open NativeOrdinaryDistributedAgenda (entry registered offsets plans Runtime)
open NativeOrdinaryWorldReplay (view callbacks)
open NativeOrdinaryCappedPartition (Partition)
open NativeCappedWaitingPotential (atCap total)
open NativeGapRelease (bank)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "bands" => NativeOrdinaryPieceGeometry.bands P r saved
local notation "k" => r.2.tail.length
local notation "M" => Memo P r saved
local notation "task" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "events" => NativeOrdinaryDistributedCalls.calls P r saved
local notation "d" => NativeOrdinaryDistributedSweep.driver P r saved
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "S" => Shared P
def once (j : Nat) (old : Cache P r saved) (w : S) :=
  ∀i : Fin (k+1),((events j old w).map (fun c => if c.memo.1=i then 1 else 0)).sum≤1

def shape (old : Cache P r saved) := Partition (A:=Fin n) bands old.opened old.items

def balance (j : Nat) (old : Cache P r saved) (w : S) :=
  total bands (plan).gaps (atCap (frame j) (view P r w)) (plan).width (frame j).nominal old.items+
    bank (plan).gaps (plan).width old.opened

theorem current (j : Nat) (old : Cache P r saved) (w : S) (unique : once P r saved j old w)
    (partition : shape P r saved old) (reached : ∀x,(view P r w).store.machine.reached x=0) :
    let out := (task).tick j old w
    shape P r saved out.1 ∧ balance P r saved j out.1 out.2≤balance P r saved j old w := by
  let log := events j old w
  let cb := callbacks P r saved j log
  let began : NativeOrdinaryWorldSweep.Acc S M (NativeBranchPieceAccess.height P r.1) k := ⟨w,old.opened,[],0,0,0,0⟩
  let done_ := NativeOrdinaryWorldSweep.sweep (d j) old.items began
  let local_ := NativeCappedSweep.frame (NativeColdForce.step (plan).slots #[] (plan).gaps (plan).child (frame j))
    (plan).child cb old.items old.opened (view P r w)
  have proj := NativeOrdinaryWorldReplay.exact_ P r saved j old w unique
  change NativeOrdinaryWorldProjection.project (view P r) done_=NativeOrdinaryWorldSweep.lift local_.1 at proj
  have bits : done_.opened=local_.1.opened := congrArg (·.opened) proj
  have items : done_.reverse.reverse=local_.2 := congrArg (fun acc => acc.reverse.reverse) proj
  have phys : view P r done_.state=local_.1.state := congrArg (·.state) proj
  have held := NativeOrdinaryCappedPartition.kept bands (plan).slots #[] (plan).gaps (plan).child
    (NativeOrdinaryPieceGeometry.indexed P r saved) (frame j) cb old.items old.opened (view P r w) partition
  have paid := NativeOrdinaryCappedPartition.scan_budget bands (plan).slots #[] (plan).gaps (plan).child
    (NativeOrdinaryPieceGeometry.indexed P r saved) (frame j) cb old.items old.opened (view P r w) partition
    (NativeOrdinaryWorldReplay.decreases P r saved j log) (fun i => by
      rw [reached]
      change 0≤(j:ℝ)*(plan).width+(plan).width
      have pos := (plan).positive;positivity)
  let result := (task).tick j old w
  have effective : (view P r result.2).store.machine.key=local_.1.state.store.machine.key := by
    change ((done_.state.banks.write r.1 (NativeColdProgram.fee (done_.state.banks.read r.1) _)).read r.1).store.machine.key=_
    rw [NativeOrdinaryWorldBanks.written]
    exact congrArg (fun st => st.store.machine.key) phys
  change Partition (A:=Fin n) bands done_.opened done_.reverse.reverse ∧
    total bands (plan).gaps (atCap (frame j) (view P r result.2)) (plan).width (frame j).nominal done_.reverse.reverse+
      bank (plan).gaps (plan).width done_.opened≤_
  have keys : atCap (frame j) (view P r result.2)=atCap (frame j) local_.1.state := by unfold atCap;rw [effective]
  rw [bits,items,keys]
  exact ⟨held,paid⟩

local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "st" => NativeOrdinaryDistributedHistory.execute P
local notation "visit_" => NativeOrdinaryDistributedAgenda.visit P (plans P) (offsets P)

private def Has (s : Runtime P) := ∀i : I,shape P (entry P i) (registered P i) (s.caches.read i)
private theorem fresh : Has P (st []) := by
  intro i
  change shape P (entry P i) (registered P i) ((NativeOrdinaryDistributedAgenda.initial P (plans P)).caches.read i)
  rw [show ((NativeOrdinaryDistributedAgenda.initial P (plans P)).caches.read i)=((plans P).read i).fresh from NativeOrdinaryWorldBanks.prepared _ i,
      show (plans P).read i=NativeOrdinaryDistributedSweep.compile P (entry P i) (registered P i) from NativeOrdinaryWorldBanks.prepared _ i]
  exact NativeOrdinaryCappedPartition.initial _

theorem history (past : List (A×Nat)) : Has P (st past) := by
  induction past using List.reverseRecOn with
  | nil => exact fresh P
  | append_singleton past q ih =>
    obtain ⟨a,j⟩ := q
    have eq : st (past++[(a,j)])=visit_ a j (st past) := by simp [NativeOrdinaryDistributedHistory.execute,List.foldl_append]
    intro i
    rw [eq]
    unfold NativeOrdinaryDistributedAgenda.visit
    split
    · rename_i valid
      let target : I := ⟨j,valid⟩
      by_cases selected : target=i
      · obtain rfl := selected
        dsimp only
        rw [NativeOrdinaryWorldBanks.written,show (plans P).read target=NativeOrdinaryDistributedSweep.compile P (entry P target) (registered P target) from NativeOrdinaryWorldBanks.prepared _ target]
        exact (current P (entry P target) (registered P target) _ _ _ (NativeOrdinaryDistributedCallBounds.once P past a target) (ih target)
          (fun x => (NativeOrdinaryWorldEffects.reached P past _ x).1)).1
      · dsimp only
        rw [NativeOrdinaryWorldBanks.other _ target i _ selected]
        exact ih i
    · exact ih i

theorem charged (past : List (A×Nat)) (a : A) (i : I) :
    let r := entry P i
    let j := a.val-(offsets P).get i
    let s := st past
    let out := (NativeOrdinaryDistributedSweep.compile P r (registered P i)).tick j (s.caches.read i) s.shared
    balance P r (registered P i) j out.1 out.2≤balance P r (registered P i) j (s.caches.read i) s.shared :=
  (current P (entry P i) (registered P i) _ _ _ (NativeOrdinaryDistributedCallBounds.once P past a i) (history P past i)
    (fun x => (NativeOrdinaryWorldEffects.reached P past _ x).1)).2

end UndirectedSSSP.NativeOrdinaryDistributedWaiting
