import NativeOrdinaryTemporalProgram
import NativeOrdinaryPublishedLabels

/-! Strict reverse-time bounds on the actual packet checkpoint, including
the final invocation whose cursor disappears from the real agenda. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryRetirementOrder
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryTemporalProgram (Earlier ReverseBound)
open NativeOrdinaryService (Receipt)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1600000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "ticks" => NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r)

theorem earlier {j k : Nat} (lt_ : j<k) : Earlier (frame j) (frame k) := by
  intro a b first next
  have left := ((NativeBranchPieceScan.contains plan _ _).mp first).2.1
  have right := ((NativeBranchPieceScan.contains plan _ _).mp next).1
  have separated : (j:ℝ)+1≤(k:ℝ) := by exact_mod_cast lt_
  have room := mul_le_mul_of_nonneg_right separated (plan).positive.le
  rw [add_mul, one_mul] at room
  exact left.trans_le (room.trans right)

variable (i : Fin (r.2.tail.length+1))
local notation "rep" => (NativeBranchPieceChildren.anchors P r).get i
local notation "child" => atom P rep
local notation "local_" => input P child
local notation "conn" => connected P child
local notation "src" => start P child
local notation "q" => NativeOrdinaryPacketService.width P r saved
local notation "pos" => (plan).positive
local notation "light" => NativeOrdinaryPacketService.spans P r saved i
local notation "Rec" => NativeOrdinaryOnlineService.Incoming P r i

theorem executed (opening : ℝ) (events : List (Nat × List Rec))
    (registered_ : (events.map Prod.fst).Sublist (List.range ticks)) :
    (NativeOrdinaryPacketService.execute P r saved i opening events).state.samples.Pairwise ReverseBound := by
  let row := fun (v : Nat × List Rec) => (frame v.1, v.2.map Receipt.toSeed)
  have order := (List.pairwise_lt_range (n:=ticks)).sublist registered_
  have sorted : (events.map row).Pairwise (fun a b => Earlier a.1 b.1) := by
    rw [List.pairwise_map] at order ⊢
    exact order.imp (fun h => earlier P r saved h)
  let posted := fun v : Nat × List Rec => (frame v.1,v.2)
  let feed := fun v : NativeClockMachine.Frame (q:ℝ) × List Rec => (v.1,v.2.map Receipt.toSeed)
  have frames (xs : List (Nat × List Rec)) : (xs.map posted).map feed=xs.map row := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact congrArg (List.cons (row a)) ih
  change (NativeOrdinaryService.runRows local_ conn src 0 4 (by decide) q pos light opening (plan).cap
    ((events.map posted).map feed)).state.samples.Pairwise ReverseBound
  rw [frames]
  exact NativeOrdinaryTemporalProgram.run local_ conn src 0 4 (by decide) q pos light opening (plan).cap (events.map row) sorted

local notation "I" => Fin (rows P).length
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "queue" => NativeOrdinaryTicketDispatch.stream P
local notation "prefix_" => NativeOrdinaryPublishedLabels.prefix_ P
local notation "bookrun" => NativeOrdinaryOutputAgenda.Runtime P
local notation "lift" => NativeOrdinaryOutputAgenda.erase P
local notation "written" => NativeOrdinaryOutputAgenda.visit P (NativeOrdinaryOutputAgenda.plans P) (offsets P)
local notation "visit" => NativeOrdinaryDistributedAgenda.visit P (NativeOrdinaryDistributedAgenda.plans P) (offsets P)

theorem «prefix» (taken : List (A×Nat)) : lift (prefix_ taken)=NativeOrdinaryDistributedHistory.execute P taken := by
  have go (xs : List (A×Nat)) (s : bookrun) :
      lift (xs.foldl (fun st p => written p.1 p.2 st) s)=xs.foldl (fun st p => visit p.1 p.2 st) (lift s) := by
    induction xs generalizing s with
    | nil => rfl
    | cons p xs ih =>
      exact (ih (written p.1 p.2 s)).trans
        (congrArg (xs.foldl (fun st p => visit p.1 p.2 st)) (NativeOrdinaryOutputAgenda.visit_eq P _ _ s))
  unfold NativeOrdinaryPublishedLabels.prefix_ NativeOrdinaryDistributedHistory.execute
  rw [go,NativeOrdinaryOutputAgenda.initial_eq]

local notation "Call_" => fun k : I => NativeOrdinaryWorldCalls.Call
  (NativeOrdinaryDistributedSweep.Shared P × NativeOrdinaryOriginalBook.Book P)
  (NativeOrdinaryDistributedSweep.Memo P (entry P k) (registered P k)) (entry P k).2.tail.length

def SortedCall (k : I) (j : Nat) (c : Call_ k) : Prop :=
  (((NativeOrdinaryCallbackRuntime.install P (entry P k) (registered P k) c.memo.1).call j c.memo.2 c.before.1.mail).1.resident.state.samples).Pairwise ReverseBound

theorem actual (taken rest : List (A×Nat)) (a : A) (k : I) (occurred : taken++(a,k.val)::rest=queue) :
    ∀ (c : Call_ k),c∈NativeOrdinaryPublishedLabels.calls P (entry P k) (registered P k)
      (a.val-(offsets P).get k) ((prefix_ taken).caches.read k) (prefix_ taken).shared →
      SortedCall P k (a.val-(offsets P).get k) c := by
  let packet := entry P k
  let j := a.val-(offsets P).get k
  let st := prefix_ taken
  let times := taken.filterMap (NativeOrdinaryDistributedTickets.read P k)
  let d := NativeOrdinaryOutputSweep.driver P packet (registered P k) j
  let history := NativeOrdinaryDistributedHistory.History P packet (registered P k)
  have old := NativeOrdinaryDistributedHistory.actual P taken k
  rw [←«prefix» P taken] at old
  have fresh := (NativeOrdinaryDistributedHistory.licensed P packet (registered P k) times j).first
  intro c selected
  have stored := NativeOrdinaryWorldCalls.backed d (history times) fresh (st.caches.read k).items
    ⟨st.shared,(st.caches.read k).opened,[],0,0,0,0⟩ old c selected
  let plain : NativeOrdinaryWorldCalls.Call (NativeOrdinaryDistributedSweep.Shared P)
      (NativeOrdinaryDistributedSweep.Memo P packet (registered P k)) packet.2.tail.length := ⟨c.index,c.memo,c.before.1⟩
  obtain ⟨opening,events,chron,same⟩ := NativeOrdinaryDistributedCalls.finished P packet (registered P k) times j plain stored
  have sub : (events.map Prod.fst).Sublist (List.range (NativeBranchPayments.count
      (NativeBranchCalendarGeometry.ofInput P) (horizon P packet))) := by
    apply chron.trans
    rw [←NativeOrdinaryDistributedTickets.history P k, ←occurred, List.filterMap_append]
    have tick : NativeOrdinaryDistributedTickets.read P k (a,k.val)=some j := by
      simp [NativeOrdinaryDistributedTickets.read,j]
    rw [List.filterMap_cons,tick]
    exact List.Sublist.append (List.Sublist.refl times) (List.Sublist.cons_cons _ (List.nil_sublist _))
  have proof := executed P packet (registered P k) c.memo.1 opening events sub
  change ((NativeOrdinaryDistributedCalls.checkpoint P packet (registered P k) j plain).2.resident.state.samples).Pairwise ReverseBound
  rw [same]
  exact proof

end UndirectedSSSP.NativeOrdinaryRetirementOrder
