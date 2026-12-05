import NativeOrdinarySeenSamples
import NativeOrdinaryAtomRetirements

/-! A single actual retiring callback accounts for every installed handle of a child. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryRetiredArchive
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

def Observed (st : session) : Prop :=
  ∃past a rest,past++(a,k.val)::rest=queue ∧
    let old := NativeOrdinaryPublishedLabels.prefix_ P past
    let j := a.val-(NativeOrdinaryDistributedAgenda.offsets P).get k
    ∃c∈NativeOrdinaryPublishedLabels.calls P r saved j (old.caches.read k) old.shared,
      c.memo.1=i ∧ HEq (((NativeOrdinaryCallbackRuntime.install P r saved c.memo.1).call
        j c.memo.2 c.before.1.mail).1.resident) st

structure Archive where
  resident : session
  observed : Observed P k i resident
  closed : resident.cache=none
  complete : ∀a : Fin K,∃e∈resident.state.samples,e.handle=a
  ordered : resident.state.samples.Pairwise NativeOrdinaryTemporalProgram.ReverseBound
  covered : NativeOrdinarySeenSamples.Covered P r saved i resident

theorem returned : Nonempty (Archive P k i) := by
  obtain ⟨past,a,rest,whole,c,called,which,gone⟩ := NativeOrdinaryAtomRetirements.returned P k i
  subst i
  let j := a.val-(NativeOrdinaryDistributedAgenda.offsets P).get k
  let out := ((NativeOrdinaryCallbackRuntime.install P r saved c.memo.1).call
    j c.memo.2 c.before.1.mail).1.resident
  refine ⟨⟨out,⟨past,a,rest,whole,c,called,rfl,HEq.rfl⟩,gone,?_,?_,?_⟩⟩
  · exact (NativeOrdinaryRetiringCalls.retired P past rest a k whole c called).1 gone
  · exact NativeOrdinaryRetirementOrder.actual P past rest a k whole c called
  · exact NativeOrdinarySeenSamples.seen P k past rest a whole c called

end UndirectedSSSP.NativeOrdinaryRetiredArchive
