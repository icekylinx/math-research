import NativeOrdinaryPhysicalIngress
import NativeOrdinaryFreshCell
import NativeOrdinaryLightWords

/-! The stored tight reading and its physical exterior deposit come from
the same real callback, in the true-distance cell of the sending copy. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryArchiveEmission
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

local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "flags" => NativeBranchDispatch.flags P
local notation "prepare" => NativeOrdinaryHandoff.prepare P r saved i
local notation "dist" => NativeBranchDispatch.distance P
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved

theorem emitted (book : NativeOrdinaryRetiredArchive.Archive P k i) (cp : LocalCopies.Copy V)
    (seen : NativeOrdinaryLightWords.Reached P k i book cp) (y : Fin n) (id : Fin m)
    (edge : LocalArms.Uses P.edges (home cp.site) id y) (outside : (flags).get id=false) :
    ∃ (past : List (A×Nat)) (a : A) (rest : List (A×Nat)),past++(a,k.val)::rest=queue ∧
      let st := NativeOrdinaryPublishedLabels.prefix_ P past
      let j := a.val-(NativeOrdinaryDistributedAgenda.offsets P).get k
      (frame j).slice.Contains (dist (home cp.site):ℝ) ∧
      ∃c∈NativeOrdinaryPublishedLabels.calls P r saved j (st.caches.read k) st.shared,
        ∃d∈((NativeOrdinaryCallbackRuntime.install P r saved c.memo.1).call j c.memo.2 c.before.1.mail).2.2,
          d.head=y ∧ d.price=dist (home cp.site)+(P.edges.get id).weight := by
  obtain ⟨e,mem,who,_,time,direct⟩ := seen
  have lower := ((NativeOrdinaryRetainedInbox.archive P k i book).1.2.actual e mem).2.2.2.1
  have eq := le_antisymm time lower
  rw [who,NativeOrdinaryLightWords.alias_price P k i] at eq direct
  obtain ⟨past,a,rest,ticket,c,logged,idx,event,fresh,same⟩ := NativeOrdinaryReadingOrigins.archive P k i book e mem
  subst i
  have equal : event=e := eq_of_heq same
  subst e
  have fit := NativeOrdinaryFreshCell.actual P past a k c logged event fresh
  rw [eq] at fit
  refine ⟨past,a,rest,ticket,fit,c,logged,?_⟩
  let j := a.val-(NativeOrdinaryDistributedAgenda.offsets P).get k
  let result := (NativeOrdinaryCallbackRuntime.install P r saved c.memo.1).call j c.memo.2 c.before.1.mail
  have paid : event.before.direct event.handle=some (dist (home cp.site)) := by rw [who];exact direct
  have sent := NativeOrdinaryPhysicalIngress.issued P k c.memo.1 c.memo.2.resident.state.samples result.1.resident.state.samples
    event fresh cp who.symm _ paid y id edge outside
  obtain ⟨letter,hit,at_,price,_⟩ := NativeOrdinaryPhysicalIngress.exported P k c.memo.1 j c.memo.2 c.before.1.mail _ sent
  exact ⟨letter,hit,at_,price⟩

end UndirectedSSSP.NativeOrdinaryArchiveEmission
