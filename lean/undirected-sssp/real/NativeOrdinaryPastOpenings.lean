import NativeOrdinaryCalledMasks
import NativeOrdinaryReadingOrigins
import NativeOrdinaryFreshCell

/-! A handle whose archived sample belongs strictly to an earlier cell forces its actual atom bit to be open before the later ticket. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPastOpenings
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

private theorem earlier {T U : Type} (f : T→Option U) (xs ys : List T) (x y : T) (xs' ys' : List T)
    (eq : xs++x::xs'=ys++y::ys') (counts : (xs.filterMap f).length<(ys.filterMap f).length) :
    ∃mid,ys=xs++x::mid := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact False.elim (Nat.lt_irrefl _ counts)
    | cons a as =>
      have same : x=a := (List.cons.inj eq).1
      exact ⟨as,by simp [same]⟩
  | cons a as ih =>
    cases ys with
    | nil => exact False.elim (Nat.not_lt_zero _ counts)
    | cons b bs =>
      obtain ⟨rfl,remain⟩ := List.cons.inj eq
      have sub : (as.filterMap f).length<(bs.filterMap f).length := by
        cases stored : f a <;> simpa [List.filterMap_cons,stored] using counts
      obtain ⟨mid,after_⟩ := ih bs remain sub
      exact ⟨mid,by rw [after_];rfl⟩

open NativeOrdinaryDistributedAgenda (offsets)
open NativeOrdinaryPublishedLabels (prefix_)
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "slot_" => fun (a : A) => a.val-(offsets P).get k

/-- A real callback for this atom occurred no later than a given nominal time. -/
def StartedBy (limit : ℝ) : Prop :=
  ∃(past : List (A×Nat)) (a : A) (rest : List (A×Nat)),past++(a,k.val)::rest=queue ∧
    (slot_ a:ℝ)*(plan).width≤limit ∧ ∃c∈NativeOrdinaryPublishedLabels.calls P r saved (slot_ a)
      ((prefix_ P past).caches.read k) (prefix_ P past).shared,c.memo.1=i

theorem archive (archive_ : NativeOrdinaryRetiredArchive.Archive P k i) (e : sample)
    (logged : e∈archive_.resident.state.samples) (limit : ℝ) (cheap : e.reading.event.key≤limit) :
    StartedBy P k i limit := by
  obtain ⟨began,b,after_,source_,c,called,which,event,fresh,same⟩ := NativeOrdinaryReadingOrigins.archive P k i archive_ e logged
  subst i
  have equal : event=e := eq_of_heq same
  have placed := NativeOrdinaryFreshCell.actual P began b k c called event fresh
  rw [equal] at placed
  exact ⟨began,b,after_,source_,((NativeBranchPieceScan.contains plan _ _).mp placed).1.trans cheap,c,called,rfl⟩

theorem before (past tail : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::tail=queue) (limit : ℝ)
    (recorded : StartedBy P k i limit) (cheap : limit<(slot_ a:ℝ)*(plan).width) :
    ((prefix_ P past).caches.read k).opened.get i=true := by
  obtain ⟨began,b,after_,source_,low,c,called,which⟩ := recorded
  subst i
  have before : slot_ b<slot_ a := by
    by_contra! wrong
    have later := mul_le_mul_of_nonneg_right (show (slot_ a:ℝ)≤slot_ b from by exact_mod_cast wrong) (plan).positive.le
    exact cheap.not_ge (later.trans low)
  have start_ := (NativeOrdinaryRetiringCalls.ordinal P began after_ b k source_).1
  have end_ := (NativeOrdinaryRetiringCalls.ordinal P past tail a k ticket).1
  have counts : (began.filterMap (NativeOrdinaryDistributedTickets.read P k)).length<(past.filterMap (NativeOrdinaryDistributedTickets.read P k)).length := by
    rw [start_,end_];exact before
  obtain ⟨mid,where_⟩ := earlier (NativeOrdinaryDistributedTickets.read P k) began past (b,k.val) (a,k.val)
    after_ tail (source_.trans ticket.symm) counts
  rw [where_]
  exact NativeOrdinaryCalledMasks.holds P k began mid b c called

theorem marked (past tail : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::tail=queue)
    (archive : NativeOrdinaryRetiredArchive.Archive P k i) (e : sample) (logged : e∈archive.resident.state.samples)
    (cheap : e.reading.event.key<(slot_ a:ℝ)*(plan).width) :
    ((prefix_ P past).caches.read k).opened.get i=true := by
  exact before P k i past tail a ticket e.reading.event.key (NativeOrdinaryPastOpenings.archive P k i archive e logged _ le_rfl) cheap

end UndirectedSSSP.NativeOrdinaryPastOpenings
