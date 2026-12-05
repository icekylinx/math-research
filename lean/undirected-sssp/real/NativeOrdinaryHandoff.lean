import NativeOrdinaryOnlineService
import NativeOrdinaryExteriorRowWork
import NativeOrdinaryArchiveReceipts

/-! Export genuine globally attained candidates from precisely the newly
committed callbacks of an ordinary service. Every exterior row price uses
the callback's physical direct balance and the numbered input edge. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryHandoff
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryService (Receipt Seed)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
set_option maxHeartbeats 200000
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
local notation "directory_" => NativeOrdinaryExteriorRows.directory P r i
local notation "Issued" => NativeOrdinaryExteriorRows.Dart P r i
local notation "outgraph" => NativeOrdinaryPacketService.project P r i
local notation "roads" => fun j => outgraph (NativeSubatomBusinessRows.issued local_ conn src 0 j)

structure Proposal (n m : Nat) where
  head : Fin n
  original : Fin m
  price : ℝ≥0
  deriving DecidableEq

def price (d : Issued) (w : ℝ≥0) : Proposal n m := ⟨d.head,d.id,w+(P.edges.get d.id).weight⟩

/-- All callbacks use the table captured at installation. The archive reader
stops on the previous head, so a resumption skips its own old emissions. -/
def prepare : List sample→List sample→List (Proposal n m) :=
  let registered := directory_
  let charge := price P r i
  fun previous after_ =>
    (NativeOrdinaryArchiveReceipts.fresh previous after_).flatMap (fun z =>
      match z.before.direct z.handle with
      | none => []
      | some value => (registered.get z.handle).map (fun d => charge d value))

theorem originated (old next : List sample) (z : Proposal n m) (found : z∈prepare P r saved i old next) :
    ∃e∈NativeOrdinaryArchiveReceipts.fresh old next,∃w,
      e.before.direct e.handle=some w ∧ ∃d∈(directory_).get e.handle,z=price P r i d w := by
  obtain ⟨e,committed,got⟩ := List.mem_flatMap.mp found
  refine ⟨e,committed,?_⟩
  cases source : e.before.direct e.handle with
  | none => rw [source] at got;cases got
  | some w =>
    rw [source] at got
    obtain ⟨d,row,eq⟩ := List.mem_map.mp got
    exact ⟨w,rfl,d,row,eq.symm⟩

theorem certified (st : Session) (j : Nat) (xs : List Rec) (valid : ready st)
    (prior : PhysicalBusiness.Feasible G P.source point st.state.store.machine.body.physical.direct) :
    let next := step_ st (frame j) (xs.map Receipt.toSeed)
    let sent := prepare P r saved i st.state.samples next.state.samples
    ∀z∈sent,OriginalOutput.OriginalWalk G P.source z.head z.price := by
  intro next sent z found
  obtain ⟨e,recent,w,donor,d,listed,rfl⟩ := originated P r saved i _ _ z found
  have guarantee := (NativeOrdinaryArchiveReceipts.read local_ conn src 0 4 (by decide) q pos span roads
    st (frame j) xs valid prior).2 e recent
  have eq : (NativeSubatomBusinessRows.handle local_ conn src 0) d.tail=e.handle := by
    change d∈(BusinessIndex.bucketed _ _).get _ at listed
    rw [BusinessIndex.bucketed_at] at listed
    exact Option.some.inj (of_decide_eq_true (List.mem_filter.mp listed).2)
  have walk := guarantee e.handle w donor
  rw [←eq] at walk
  exact (NativeOrdinaryExteriorRows.relax P r i d w walk).walk

theorem order (st : Session) (j : Nat) (xs : List Rec) (valid : ready st)
    (prior : PhysicalBusiness.Feasible G P.source point st.state.store.machine.body.physical.direct) :
    let next := step_ st (frame j) (xs.map Receipt.toSeed)
    let recent := NativeOrdinaryArchiveReceipts.fresh st.state.samples next.state.samples
    next.state.samples=recent++st.state.samples ∧ (recent.map NativePhysicalCalendar.Sample.handle).Nodup :=
  by
    intro next recent
    have partition := (NativeOrdinaryArchiveReceipts.read local_ conn src 0 4 (by decide) q pos span roads
      st (frame j) xs valid prior).1
    have unique : (next.state.samples.map NativePhysicalCalendar.Sample.handle).Nodup :=
      (NativeOrdinaryService.step_valid local_ conn src 0 4 (by decide) q pos span st (frame j) _ valid).1.1
    change next.state.samples=recent++st.state.samples at partition
    rw [partition,List.map_append] at unique
    exact ⟨partition,(List.nodup_append.mp unique).1⟩

end UndirectedSSSP.NativeOrdinaryHandoff
