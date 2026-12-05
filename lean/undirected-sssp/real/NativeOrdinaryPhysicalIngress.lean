import NativeOrdinaryReadingOrigins
import NativeOrdinaryWireDeadlines

/-! An outgoing original edge receives an actual priced deposit in the fresh callback which read its source copy. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPhysicalIngress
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

theorem issued (old next : List sample) (e : sample) (fresh : e∈NativeOrdinaryArchiveReceipts.fresh old next)
    (cp : LocalCopies.Copy V) (name : handle cp=e.handle) (p : ℝ≥0) (read : e.before.direct e.handle=some p)
    (y : Fin n) (j : Fin m) (edge : OriginalOutput.Incident G j (home cp.site) (P.edges.get j).weight y)
    (outside : (flags).get j=false) :
    (⟨y,j,p+(P.edges.get j).weight⟩ : NativeOrdinaryHandoff.Proposal n m)∈prepare old next := by
  obtain ⟨d,where_,_,head,which⟩ := NativeOrdinaryExteriorRows.issued P r i cp y j edge outside
  apply List.mem_flatMap.mpr
  refine ⟨e,fresh,?_⟩
  rw [read]
  apply List.mem_map.mpr
  refine ⟨d,name ▸ where_,?_⟩
  simp [NativeOrdinaryHandoff.price,head,which]

theorem exported (j : Nat) (session_ : live) (box : NativeOrdinaryCallbackRuntime.Mail P)
    (z : NativeOrdinaryHandoff.Proposal n m) 
    (sent : z∈prepare session_.resident.state.samples (((NativeOrdinaryCallbackRuntime.install P r saved i).call j session_ box).1.resident.state.samples)) :
    ∃d∈((NativeOrdinaryCallbackRuntime.install P r saved i).call j session_ box).2.2,
      d.head=z.head ∧ d.price=z.price ∧ d.via=some z.original := by
  let task := NativeOrdinaryCallbackRuntime.install P r saved i
  let next := (task.call j session_ box).1.resident
  let xs := prepare session_.resident.state.samples next.state.samples
  have observed : ((task.call j session_ box).2.2.map (fun d => (d.head,d.price,d.via)))=
      xs.map (fun e => (e.head,e.price,some e.original)) := NativeOrdinaryMailbox.exported P _ _
  have found : (z.head,z.price,some z.original)∈((task.call j session_ box).2.2.map (fun d => (d.head,d.price,d.via))) := by
    rw [observed]
    exact List.mem_map.mpr ⟨z,sent,rfl⟩
  obtain ⟨d,hd,eq⟩ := List.mem_map.mp found
  exact ⟨d,hd,congrArg Prod.fst eq,congrArg (fun u => u.2.1) eq,congrArg (fun u => u.2.2) eq⟩

theorem actual (book : NativeOrdinaryRetiredArchive.Archive P k i) (e : sample)
    (logged : e∈book.resident.state.samples) (cp : LocalCopies.Copy V) (name : handle cp=e.handle)
    (p : ℝ≥0) (paid : e.before.direct e.handle=some p) (y : Fin n) (edgeId : Fin m)
    (edge : OriginalOutput.Incident G edgeId (home cp.site) (P.edges.get edgeId).weight y)
    (outside : (flags).get edgeId=false) :
    ∃ (past : List (A×Nat)) (a : A) (rest : List (A×Nat)),past++(a,k.val)::rest=queue ∧
      let st := NativeOrdinaryPublishedLabels.prefix_ P past
      let j := a.val-(NativeOrdinaryDistributedAgenda.offsets P).get k
      ∃c∈NativeOrdinaryPublishedLabels.calls P r saved j (st.caches.read k) st.shared,c.memo.1=i ∧
        let run := (NativeOrdinaryCallbackRuntime.install P r saved c.memo.1).call j c.memo.2 c.before.1.mail
        ∃d∈run.2.2,d.head=y ∧ d.price=p+(P.edges.get edgeId).weight ∧ d.via=some edgeId := by
  obtain ⟨past,a,rest,whole,c,called,idx,ev,fresh,same⟩ := NativeOrdinaryReadingOrigins.archive P k i book e logged
  subst i
  have equal : ev=e := eq_of_heq same
  subst e
  refine ⟨past,a,rest,whole,c,called,rfl,?_⟩
  let j := a.val-(NativeOrdinaryDistributedAgenda.offsets P).get k
  let next := ((NativeOrdinaryCallbackRuntime.install P r saved c.memo.1).call j c.memo.2 c.before.1.mail).1.resident
  have offer := issued P k c.memo.1 c.memo.2.resident.state.samples next.state.samples ev fresh cp name p paid y edgeId edge outside
  exact exported P k c.memo.1 j c.memo.2 c.before.1.mail _ offer

end UndirectedSSSP.NativeOrdinaryPhysicalIngress
