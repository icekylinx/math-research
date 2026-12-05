import NativeOrdinaryPastOpenings
import NativeOrdinaryBandDirectory

/-! The final cold ranges of a real due ticket exclude every child whose archive contains a strictly earlier sample. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryStaleRanges
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096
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


open NativeCappedFinalRoster (Piece raw)
open NativeCappedSpatial (read projected)
open NativeOrdinaryDistributedAgenda (offsets)
open NativeOrdinaryWorldSweep (Acc)
local notation "st_" => NativeOrdinaryDistributedHistory.execute P
local notation "d" => NativeOrdinaryDistributedSweep.driver P r saved
local notation "task" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "band" => NativeOrdinaryPieceGeometry.bands P r saved
local notation "C" => Fin (r.2.tail.length+1)
local notation "jOf" => fun (a : A) => a.val-(offsets P).get k

def Older (j : Nat) := ∃(book : NativeOrdinaryRetiredArchive.Archive P k i) (e : sample),
  e∈book.resident.state.samples ∧ e.reading.event.key<(j:ℝ)*(plan).width

private theorem cold {A M : Type} {k : Nat} {owns : Fin (k+1)→A→Prop} {ok : NativeCappedSpatial.MemoOK A M k}
    {flags : Vector Bool (k+1)} {fin : A→Bool} {parts : List (Piece M k)}
    (form : ∀v,NativeCappedCheckpoint.Form owns ok v (read parts v) (flags.get v) fin)
    {l h v : Fin (k+1)} {ord : l.val≤h.val} (listed : Piece.cold l h ord∈parts)
    (lo : l.val≤v.val) (hi : v.val≤h.val) : flags.get v=false := by
  have mem := NativeCappedSavedRoster.read_mem parts listed v (show projected v (.cold l h ord : Piece M k)=[none]
    from ite_eq_left ⟨lo,hi⟩)
  have saved := form v
  cases e : read parts v with
  | nil => rw [e] at mem;cases mem
  | cons x xs =>
    rw [e] at saved mem
    cases xs with
    | nil => obtain rfl := List.mem_singleton.mp mem;exact saved.1
    | cons y ys => cases x <;> exact False.elim saved

theorem excludes (past tail : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::tail=queue) :
    let s := st_ past
    let done_ := (task).tick (jOf a) (s.caches.read k) s.shared
    ∃parts,done_.1.items=parts.map (raw band) ∧
      ∀(l h : C) (ord : l.val≤h.val),Piece.cold l h ord∈parts →
        ∀v : C,l.val≤v.val → v.val≤h.val → ¬Older P k v (jOf a) := by
  let s := st_ past
  let j := jOf a
  let cache := s.caches.read k
  let out := (task).tick j cache s.shared
  have shape := (NativeOrdinaryDistributedWaiting.current P r saved j cache s.shared
    (NativeOrdinaryDistributedCallBounds.once P past a k) (NativeOrdinaryDistributedWaiting.history P past k)
    (fun x => (NativeOrdinaryWorldEffects.reached P past _ x).1)).1
  obtain ⟨parts,stored,form⟩ := shape
  refine ⟨parts,stored,?_⟩
  intro l h ord held v lo hi aged
  obtain ⟨book,e,seen,earlier⟩ := aged
  have opened : cache.opened.get v=true := by
    change ((st_ past).caches.read k).opened.get v=true
    rw [←NativeOrdinaryRetirementOrder.prefix P past]
    exact NativeOrdinaryPastOpenings.marked P k v past tail a ticket book e seen earlier
  let base : Acc (NativeOrdinaryDistributedSweep.Shared P) (NativeOrdinaryDistributedSweep.Memo P r saved)
      (NativeBranchPieceAccess.height P r.1) r.2.tail.length := ⟨s.shared,cache.opened,[],0,0,0,0⟩
  have still : out.1.opened.get v=true :=
    NativeOrdinaryStickyMasks.swept (d j) (NativeOrdinaryDistributedProbeLedger.valid P r saved j) cache.items base v opened
  have absent : out.1.opened.get v=false := cold form held lo hi
  exact Bool.noConfusion (still.symm.trans absent)

end UndirectedSSSP.NativeOrdinaryStaleRanges
