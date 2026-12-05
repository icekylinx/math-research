import NativeOrdinaryFreshCell
import NativeOrdinaryRetainedInbox

/-! Every sample in a retiring physical session was read by the end of its actual callback. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryClosureTime
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryService (Receipt Seed)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option maxHeartbeats 1300000
set_option pp.maxSteps 3000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "Child" => Fin (r.2.tail.length+1)
variable (i : Fin (r.2.tail.length+1))
local notation "rep" => (NativeBranchPieceChildren.anchors P r).get i
local notation "child" => atom P rep
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "local_" => input P child
local notation "conn" => connected P child
local notation "src" => start P child
local notation "pts" => NativeSubatomPositiveRoutes.anchors local_ conn src 0
local notation "point" => NativeBranchAtomPrograms.site P child ∘ (pts).site
local notation "G" => OriginalSSSP.Graph P.edges
local notation "q" => NativeOrdinaryPacketService.width P r saved
local notation "pos" => (plan).positive
local notation "span" => NativeOrdinaryPacketService.spans P r saved i
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph local_ conn src 0) (NativeSubatomZeroNames.zero local_ conn src 0)).1
local notation "wires" => NativeSubatomBusinessRows.wires local_ conn src 0
local notation "graph" => OriginalSSSP.Graph local_
local notation "tree" => NativeClippedDiscovery.tree local_ q conn src 0 4 (by decide) pos
local notation "all_" => NativeClippedDiscovery.complete local_ q conn src 0 4 (by decide) pos
local notation "clock" => (tree).erase mark
local notation "slot" => NativeOrdinaryAddresses.slots tree all_
local notation "size" => NativeOrdinaryAddresses.h K
local notation "addr" => NativeOrdinaryAddresses.address tree all_
local notation "source_" => NativeSubatomBusinessRows.handle local_ conn src 0 (LocalCopies.native src .inward)
local notation "root" => fun _ : Fin K => (0:Nat)
local notation "names" => some ∘ (tree).name mark
local notation "ports" => NativeOrdinaryWriters.ports root 0 source_
local notation "loc" => (⟨ports,names,addr⟩ : NativePhysicalCalendar.Addressing (Fin K) (Fin K) clock)
local notation "writer" => NativeOrdinaryWriters.dispatch graph (pts).site wires root 0 source_
local notation "directory" => NativeOrdinaryMeteredJob.prepare graph (pts).site wires root 0 source_
local notation "visitor" => NativeCappedIndexedJob.visitor slot loc writer
local notation "code" => NativeOrdinaryService.compile local_ conn src 0 4 (by decide) q pos span
local notation "Rec" => Receipt G P.source point
local notation "S" => NativeColdPhysical.State (Fin K) (Fin K) clock size
local notation "Session" => NativeOrdinaryService.Session local_ conn src 0 4 (by decide) q pos span
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "begin_" => NativeOrdinaryService.begin local_ conn src 0 4 (by decide) q pos span
local notation "step_" => NativeOrdinaryService.step local_ conn src 0 4 (by decide) q pos span
local notation "ready" => NativeOrdinaryService.Ready local_ conn src 0 4 (by decide) q pos span

local notation "sample" => NativePhysicalCalendar.Sample (Fin K) (Fin K) clock

local notation "shape" => Classical.choice (NativeOrdinaryService.shape local_ conn src 0 4 (by decide) q pos span)
local notation "ticks" => NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r)
local notation "parent" => fun j => NativeClockMachine.Parent.localCell (frame j)
local notation "business" => NativeOrdinaryWriters.writers graph (pts).site wires root
local notation "origin" => (⟨id,id⟩ : NativeClockPhysical.Path clock clock)

local notation "valid_" => NativeOrdinaryTemporalProgram.ValidCache local_ conn src 0 4 (by decide) q pos span
local notation "execute" => NativeOrdinaryPacketService.execute P r saved i

theorem window (lo : ℝ) (xs : List (Nat×List Rec)) (j : Nat) (prior : ∀z∈xs,z.1≤j) :
    ∀e∈(execute lo xs).state.samples,e.reading.event.key<(j:ℝ)*(plan).width+(plan).width := by
  induction xs using List.reverseRecOn with
  | nil => intro e no;cases no
  | append_singleton xs z ih =>
    rw [NativeOrdinaryOnlineService.snoc]
    let st := execute lo xs
    have ready_ : ready st :=
      NativeOrdinaryService.unique local_ conn src 0 4 (by decide) q pos span lo (plan).cap
        (NativeOrdinaryService.eraseReceipts (xs.map (fun e => (frame e.1,e.2))))
    obtain ⟨positioned,_⟩ := NativeOrdinaryTemporalProgram.step local_ conn src 0 4 (by decide) q pos span
      st (frame z.1) (z.2.map Receipt.toSeed) ready_ (NativeOrdinaryFreshCell.cache P r saved i lo xs)
    obtain ⟨batch,added,positions,_⟩ := positioned.pieces
    intro e mem
    rw [added] at mem
    rcases List.mem_append.mp mem with fresh|old
    · obtain ⟨reading,where_,eq⟩ := positions e fresh
      have cell : (frame z.1).slice.Contains e.reading.event.key := by rw [eq];exact where_.1
      have byEnd := ((NativeBranchPieceScan.contains plan _ _).mp cell).2.1
      have le_ : (z.1:ℝ)≤j := by exact_mod_cast prior z (List.mem_append_right _ List.mem_cons_self)
      exact byEnd.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right le_ (plan).positive.le) _)
    · exact ih (fun x hx => prior x (List.mem_append_left _ hx)) e old

local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
open NativeOrdinaryDistributedAgenda (entry registered offsets)
local notation "queue" => NativeOrdinaryTicketDispatch.stream P
local notation "prefix_" => NativeOrdinaryPublishedLabels.prefix_ P
local notation "Call_" => fun k : I => NativeOrdinaryWorldCalls.Call
  (NativeOrdinaryDistributedSweep.Shared P × NativeOrdinaryOriginalBook.Book P)
  (NativeOrdinaryDistributedSweep.Memo P (entry P k) (registered P k)) (entry P k).2.tail.length

def Bounded (k : I) (j : Nat) (c : Call_ k) : Prop :=
  ∀e∈(((NativeOrdinaryCallbackRuntime.install P (entry P k) (registered P k) c.memo.1).call
      j c.memo.2 c.before.1.mail).1.resident.state.samples),
    e.reading.event.key<(j:ℝ)*(NativeBranchPieceScan.compile P (entry P k) (registered P k)).width+
      (NativeBranchPieceScan.compile P (entry P k) (registered P k)).width

theorem actual (taken rest : List (A×Nat)) (a : A) (k : I) (occurred : taken++(a,k.val)::rest=queue) :
    ∀ (c : Call_ k),c∈NativeOrdinaryPublishedLabels.calls P (entry P k) (registered P k)
      (a.val-(offsets P).get k) ((prefix_ taken).caches.read k) (prefix_ taken).shared →
      Bounded P k (a.val-(offsets P).get k) c := by
  let packet := entry P k
  let j := a.val-(offsets P).get k
  let st := prefix_ taken
  let times := taken.filterMap (NativeOrdinaryDistributedTickets.read P k)
  let late := rest.filterMap (NativeOrdinaryDistributedTickets.read P k)
  let d := NativeOrdinaryOutputSweep.driver P packet (registered P k) j
  let history := NativeOrdinaryDistributedHistory.History P packet (registered P k)
  have old := NativeOrdinaryDistributedHistory.actual P taken k
  rw [←NativeOrdinaryRetirementOrder.prefix P taken] at old
  have fresh := (NativeOrdinaryDistributedHistory.licensed P packet (registered P k) times j).first
  intro c selected
  have stored := NativeOrdinaryWorldCalls.backed d (history times) fresh (st.caches.read k).items
    ⟨st.shared,(st.caches.read k).opened,[],0,0,0,0⟩ old c selected
  let plain : NativeOrdinaryWorldCalls.Call (NativeOrdinaryDistributedSweep.Shared P)
      (NativeOrdinaryDistributedSweep.Memo P packet (registered P k)) packet.2.tail.length := ⟨c.index,c.memo,c.before.1⟩
  obtain ⟨opening,events,chron,same⟩ := NativeOrdinaryDistributedCalls.finished P packet (registered P k) times j plain stored
  let count := NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P packet)
  have all : times++j::late=List.range count := by
    rw [←NativeOrdinaryDistributedTickets.history P k,←occurred,List.filterMap_append,List.filterMap_cons]
    simp [NativeOrdinaryDistributedTickets.read,j,times,late]
  have order : (times++j::late).Pairwise (·<·) := by rw [all];exact List.pairwise_lt_range
  have before := (List.pairwise_append.mp order).2.2
  have fit (z : Nat×List (NativeOrdinaryOnlineService.Incoming P packet c.memo.1)) (mem : z∈events) : z.1≤j := by
    have prior := chron.subset (List.mem_map_of_mem (f:=Prod.fst) mem)
    rcases List.mem_append.mp prior with early|last
    · exact (before _ early _ List.mem_cons_self).le
    · exact (List.mem_singleton.mp last).le
  change ∀e∈((NativeOrdinaryDistributedCalls.checkpoint P packet (registered P k) j plain).2.resident.state.samples),_
  rw [same]
  exact window P packet (registered P k) c.memo.1 opening events j fit

end UndirectedSSSP.NativeOrdinaryClosureTime
