import NativeOrdinaryWireDeadlines
import NativeOrdinaryLocalWords

/-! A tight local numbered word propagates the physical receipt and its deadline through the same returning archive. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryTightTravel
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
set_option maxHeartbeats 600000
variable {n m h : Nat} (P : Input n m h) (k : Fin (rows P).length)
local notation "r" => NativeOrdinaryDistributedAgenda.entry P k
local notation "saved" => NativeOrdinaryDistributedAgenda.registered P k
variable (i : Fin ((r).2.tail.length+1))
local notation "child" => atom P ((NativeBranchPieceChildren.anchors P r).get i)
local notation "V" => NativeBranchAtomPrograms.vertices P child
local notation "home" => NativeBranchAtomPrograms.site P child
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "local_" => input P child
local notation "conn" => connected P child
local notation "src" => start P child
local notation "pts" => NativeSubatomPositiveRoutes.anchors local_ conn src 0
local notation "point" => home ∘ (pts).site
local notation "G" => OriginalSSSP.Graph P.edges
local notation "q" => NativeOrdinaryPacketService.width P r saved
local notation "pos" => (plan).positive
local notation "span" => NativeOrdinaryPacketService.spans P r saved i
local notation "tree" => NativeClippedDiscovery.tree local_ q conn src 0 4 (by decide) pos
local notation "clock" => (tree).erase mark
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph local_ conn src 0) (NativeSubatomZeroNames.zero local_ conn src 0)).1
local notation "sample" => NativePhysicalCalendar.Sample (Fin K) (Fin K) clock
local notation "handle" => NativeSubatomBusinessRows.handle local_ conn src 0
local notation "roads" => fun j => NativeOrdinaryPacketService.project P r i (NativeSubatomBusinessRows.issued local_ conn src 0 j)


local notation "session" => NativeOrdinaryService.Session local_ conn src 0 4 (by decide) q pos span
local notation "live" => NativeOrdinaryCallbackRuntime.Live P r saved i

local notation "I" => Fin (rows P).length
local notation "queue" => NativeOrdinaryTicketDispatch.stream P

local notation "wires" => NativeSubatomBusinessRows.wires local_ conn src 0
local notation "graph" => OriginalSSSP.Graph local_
local notation "root" => fun _ : Fin K => (0:Nat)
local notation "source_" => handle (LocalCopies.native src .inward)
local notation "address" => NativeOrdinaryAddresses.address tree all_
local notation "names" => some ∘ (tree).name mark
local notation "ports" => NativeOrdinaryWriters.ports root 0 source_
local notation "loc" => (⟨ports,names,address⟩ : NativePhysicalCalendar.Addressing (Fin K) (Fin K) clock)
local notation "business" => NativeOrdinaryWriters.writers graph (pts).site wires root
local notation "dist" => NativeBranchDispatch.distance P
local notation "Book" => NativeOrdinaryRetiredArchive.Archive P k i
local notation "records" => NativeOrdinaryTightRead.Records (ambient:=G) (src:=P.source) (point:=point) graph (pts).site wires root dist names

open NativeSubatomBusinessRows (Travel)
open NativeOrdinaryWireDeadlines (Due)
local notation "W" => NativeSubatomBusinessRows.wires local_ conn src 0
local notation "weight" => NativeSubatomBusinessRows.weight local_

theorem distance {x y : Fin K} {ids t} (path : Travel W x y ids t) :
    dist (point y)≤dist (point x)+t := by
  obtain ⟨localPath⟩ := NativeSubatomBusinessRows.physical local_ conn src 0 path
  let edge := NativeOrdinaryPacketService.project P r i localPath
  exact (NativeBranchDispatch.exact P (point y)).2 _ ((NativeBranchDispatch.exact P (point x)).1.append edge.walk)

theorem lifted (book : Book) {x y : Fin K} {ids t} (path : Travel W x y ids t)
    (start_ : sample) (known : start_∈book.resident.state.samples) (first : start_.handle=x)
    (paid : Due P k i book start_) (total : dist (point x)+t=dist (point y)) :
    ∃e∈book.resident.state.samples,e.handle=y ∧ Due P k i book e := by
  induction path with
  | nil => exact ⟨start_,known,first,paid⟩
  | @snoc ids t j prefix ih =>
    let w := ((W).get j).weight
    let u := ((W).get j).tail
    let v := ((W).get j).head
    have firstBound := distance P k i prefix
    have lastBound : dist (point v)≤dist (point u)+w := by
      have way := roads j
      exact (NativeBranchDispatch.exact P (point v)).2 _ ((NativeBranchDispatch.exact P (point u)).1.append way.walk)
    have prefixEq : dist (point x)+t=dist (point u) := by
      apply le_antisymm ?_ firstBound
      exact (add_le_add_iff_right w).mp
        (calc dist (point x)+t+w = dist (point v) := (add_assoc ..).trans total
              _ ≤ _ := lastBound)
    have edgeEq : dist (point u)+w=dist (point v) := by rw [←prefixEq,add_assoc];exact total
    obtain ⟨tail,ht,name,due⟩ := ih prefixEq
    obtain ⟨head,hh,last⟩ := book.complete v
    refine ⟨head,hh,last,?_⟩
    apply NativeOrdinaryWireDeadlines.propagate P k i book j tail head ht hh name last _ due
    rw [name,last]
    exact edgeEq

end UndirectedSSSP.NativeOrdinaryTightTravel
