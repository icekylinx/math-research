import NativeOrdinaryClosureTime

/-! No physical sample already present before an actual callback can reach the left endpoint of that ticket. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryBeforeTicket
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

theorem strict (lo : ℝ) (xs : List (Nat×List Rec)) (j : Nat) (prior : ∀z∈xs,z.1<j) :
    ∀e∈(execute lo xs).state.samples,e.reading.event.key<(j:ℝ)*(plan).width := by
  cases j with
  | zero =>
    cases xs with
    | nil => intro e mem; cases mem
    | cons z xs => exact False.elim (Nat.not_lt_zero _ (prior z List.mem_cons_self))
  | succ j =>
    intro e mem
    have bound := NativeOrdinaryClosureTime.window P r saved i lo xs j
      (fun z hz => Nat.le_of_lt_succ (prior z hz)) e mem
    simpa only [Nat.cast_succ,add_mul,one_mul] using bound

local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
open NativeOrdinaryDistributedAgenda (entry registered offsets)
local notation "queue" => NativeOrdinaryTicketDispatch.stream P
local notation "prefix_" => NativeOrdinaryPublishedLabels.prefix_ P
local notation "Call_" => fun k : I => NativeOrdinaryWorldCalls.Call
  (NativeOrdinaryDistributedSweep.Shared P × NativeOrdinaryOriginalBook.Book P)
  (NativeOrdinaryDistributedSweep.Memo P (entry P k) (registered P k)) (entry P k).2.tail.length

def Before (k : I) (j : Nat) (c : Call_ k) : Prop :=
  ∀e∈c.memo.2.resident.state.samples,e.reading.event.key<
    (j:ℝ)*(NativeBranchPieceScan.compile P (entry P k) (registered P k)).width

theorem actual (taken rest : List (A×Nat)) (a : A) (k : I) (occurred : taken++(a,k.val)::rest=queue) :
    ∀ (c : Call_ k),c∈NativeOrdinaryPublishedLabels.calls P (entry P k) (registered P k)
      (a.val-(offsets P).get k) ((prefix_ taken).caches.read k) (prefix_ taken).shared →
      Before P k (a.val-(offsets P).get k) c := by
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
  obtain ⟨opening,events,chron,same⟩ := stored
  let count := NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P packet)
  have all : times++j::late=List.range count := by
    rw [←NativeOrdinaryDistributedTickets.history P k,←occurred,List.filterMap_append,List.filterMap_cons]
    simp [NativeOrdinaryDistributedTickets.read,j,times,late]
  have order : (times++j::late).Pairwise (·<·) := by rw [all];exact List.pairwise_lt_range
  have before := (List.pairwise_append.mp order).2.2
  have fit (z : Nat×List (NativeOrdinaryOnlineService.Incoming P packet c.memo.1)) (mem : z∈events) : z.1<j :=
    before _ (chron.subset (List.mem_map_of_mem (f:=Prod.fst) mem)) _ List.mem_cons_self
  unfold Before
  rw [same]
  exact strict P packet (registered P k) c.memo.1 opening events j fit

end UndirectedSSSP.NativeOrdinaryBeforeTicket
