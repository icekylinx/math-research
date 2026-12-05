import NativeOrdinaryRetiredArchive

/-! Read the publication and ownership facts from the same retiring archive. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryArchiveCopies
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

def retired : NativeOrdinaryRetiredArchive.Archive P k i :=
  Classical.choice (NativeOrdinaryRetiredArchive.returned P k i)

theorem present (c : LocalCopies.Copy V) :
    ∃e∈(retired P k i).resident.state.samples,e.handle=handle c :=
  (retired P k i).complete (handle c)

theorem retained (e : sample) (logged : e∈(retired P k i).resident.state.samples)
    (c : LocalCopies.Copy V) (owner : handle c=e.handle) (p : ℝ≥0)
    (read : e.before.direct e.handle=some p) :
    (NativeOrdinaryOutputAgenda.labels P).get (home c.site)≤p :=
  NativeOrdinaryPublishedLabels.retained P _ _ ((retired P k i).covered e logged p read c owner)

end UndirectedSSSP.NativeOrdinaryArchiveCopies
