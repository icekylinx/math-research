import NativeOrdinaryArchivedPositions
import NativeOrdinaryReadingOrigins

/-! A newly handed-off sample lies in the very exterior frame of its actual callback. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryFreshCell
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

theorem cache (lo : ℝ) (xs : List (Nat×List Rec)) : valid_ (execute lo xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact NativeOrdinaryTemporalProgram.initialized local_ conn src 0 4 (by decide) q pos span lo (plan).cap
  | append_singleton prev z ih =>
    rw [NativeOrdinaryOnlineService.snoc]
    let st := NativeOrdinaryPacketService.execute P r saved i lo prev
    have correct : ready st := by
      exact (NativeOrdinaryService.unique local_ conn src 0 4 (by decide) q pos span lo (plan).cap
        (NativeOrdinaryService.eraseReceipts (prev.map (fun e => (frame e.1,e.2)))))
    exact (NativeOrdinaryTemporalProgram.step local_ conn src 0 4 (by decide) q pos span st (frame z.1)
      (z.2.map Receipt.toSeed) correct ih).2

theorem placed (j : Nat) (m : NativeOrdinaryCallbackRuntime.Live P r saved i) (box : NativeOrdinaryCallbackRuntime.Mail P)
    (known : valid_ m.resident) :
    let next := ((NativeOrdinaryCallbackRuntime.install P r saved i).call j m box).1.resident
    ∀e∈NativeOrdinaryArchiveReceipts.fresh m.resident.state.samples next.state.samples,
      (frame j).slice.Contains e.reading.event.key := by
  let input := NativeOrdinaryMailbox.receive P r i box.bank box.law (frame j).slice.lower
  let next := ((NativeOrdinaryCallbackRuntime.install P r saved i).call j m box).1.resident
  obtain ⟨spatial,_⟩ := NativeOrdinaryTemporalProgram.step local_ conn src 0 4 (by decide) q pos span
    m.resident (frame j) (input.map Receipt.toSeed) m.valid known
  obtain ⟨batch,added,positions,_⟩ := spatial.pieces
  have exact_ := (NativeOrdinaryArchiveReceipts.read local_ conn src 0 4 (by decide) q pos span
    (fun j => NativeOrdinaryPacketService.project P r i (NativeSubatomBusinessRows.issued local_ conn src 0 j))
    m.resident (frame j) input m.valid m.sound).1
  have same : batch=NativeOrdinaryArchiveReceipts.fresh m.resident.state.samples next.state.samples :=
    List.append_cancel_right (added.symm.trans exact_)
  intro e fresh
  obtain ⟨reading,where_,eq⟩ := positions e (same.symm ▸ fresh)
  rw [eq]
  exact where_.1

local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
open NativeOrdinaryDistributedAgenda (entry registered offsets)

theorem actual (past : List (A×Nat)) (a : A) (k : I) :
    let packet := entry P k
    let j := a.val-(offsets P).get k
    let st := NativeOrdinaryPublishedLabels.prefix_ P past
    ∀c∈NativeOrdinaryPublishedLabels.calls P packet (registered P k) j (st.caches.read k) st.shared,
      let next := ((NativeOrdinaryCallbackRuntime.install P packet (registered P k) c.memo.1).call j c.memo.2 c.before.1.mail).1.resident
      ∀e∈NativeOrdinaryArchiveReceipts.fresh c.memo.2.resident.state.samples next.state.samples,
        (NativeOrdinaryExteriorHistory.frame P packet (registered P k) j).slice.Contains e.reading.event.key := by
  let packet := entry P k
  let j := a.val-(offsets P).get k
  let st := NativeOrdinaryPublishedLabels.prefix_ P past
  let times := past.filterMap (NativeOrdinaryDistributedTickets.read P k)
  let d := NativeOrdinaryOutputSweep.driver P packet (registered P k) j
  let h := NativeOrdinaryDistributedHistory.History P packet (registered P k)
  have prev := NativeOrdinaryDistributedHistory.actual P past k
  rw [←NativeOrdinaryRetirementOrder.prefix P past] at prev
  have fresh := (NativeOrdinaryDistributedHistory.licensed P packet (registered P k) times j).first
  dsimp only
  intro c listed
  have stored := NativeOrdinaryWorldCalls.backed d (h times) fresh (st.caches.read k).items
    ⟨st.shared,(st.caches.read k).opened,[],0,0,0,0⟩ prev c listed
  obtain ⟨lo,es,_,eq⟩ := stored
  apply placed P packet (registered P k) c.memo.1 j c.memo.2 c.before.1.mail
  rw [eq]
  exact cache P packet (registered P k) c.memo.1 lo es

end UndirectedSSSP.NativeOrdinaryFreshCell
