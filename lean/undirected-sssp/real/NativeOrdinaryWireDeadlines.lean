import NativeOrdinaryArchivedReceipts
import NativeCappedScalarOrder

/-! Tightness propagates across an installed local wire, through both scalar scheduling and the direct read. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWireDeadlines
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

private theorem ordered {X : Type} {R S : X → X → Prop} {xs : List X} (one : xs.Pairwise R) (two : xs.Pairwise S)
    {u v : X} (hu : u∈xs) (hv : v∈xs) (diff : u≠v) : (R u v ∧ S u v) ∨ (R v u ∧ S v u) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨a,aa⟩ := List.pairwise_cons.mp one
    obtain ⟨b,bb⟩ := List.pairwise_cons.mp two
    rcases List.mem_cons.mp hu with rfl | past
    · rcases List.mem_cons.mp hv with equal | rest
      · exact False.elim (diff equal.symm)
      · exact .inl ⟨a _ rest,b _ rest⟩
    · rcases List.mem_cons.mp hv with rfl | rest
      · exact .inr ⟨a _ past,b _ past⟩
      · exact ih aa bb past rest


private theorem unique_by {X Y : Type} (f : X→Y) {xs : List X} (unique : (xs.map f).Nodup)
    {x y : X} (known : x∈xs) (seen : y∈xs) (equal : f x=f y) : x=y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp known with rfl|kx
    · rcases List.mem_cons.mp seen with rfl|ky
      · rfl
      · exact False.elim (fresh (List.mem_map.mpr ⟨y,ky,equal.symm⟩))
    · rcases List.mem_cons.mp seen with rfl|ky
      · exact False.elim (fresh (List.mem_map.mpr ⟨x,kx,equal⟩))
      · exact ih tail kx ky

def Due (book : Book) (e : sample) : Prop :=
  NativeOrdinaryArchivedReceipts.opening P k i book≤(dist (point e.handle):ℝ) ∧
    e.reading.event.key≤(dist (point e.handle):ℝ) ∧ e.before.direct e.handle=some (dist (point e.handle))

theorem propagate (book : Book) (j : Fin (NativeSubatomProgram.rows local_ conn src 0).length)
    (tail head : sample) (logged : tail∈book.resident.state.samples) (seen : head∈book.resident.state.samples)
    (from_ : tail.handle=((wires).get j).tail) (to_ : head.handle=((wires).get j).head)
    (tight : dist (point tail.handle)+((wires).get j).weight=dist (point head.handle))
    (fund : Due P k i book tail) : Due P k i book head := by
  by_cases same : tail=head
  · subst head
    exact fund
  let certified := NativeOrdinaryArchivedReceipts.certified P k i book
  let hist := certified.writes
  obtain ⟨namedA,idA,snapA,_,_,_⟩ := hist.actual tail logged
  obtain ⟨namedB,_,_,_,_,_⟩ := hist.actual head seen
  have addrA : address tail.handle=tail.reading.address := by
    rw [←Option.some.inj namedA]
    exact NativeOrdinaryAddresses.inverse tree all_ _
  have addrB : address head.handle=head.reading.address := by
    rw [←Option.some.inj namedB]
    exact NativeOrdinaryAddresses.inverse tree all_ _
  have paid := NativeOrdinaryHandlePrices.paid P r saved i j
  rw [←from_,←to_,addrA,addrB] at paid
  have eq : (dist (point tail.handle):ℝ)+(((wires).get j).weight:ℝ)=(dist (point head.handle):ℝ) := by exact_mod_cast tight
  have opening := fund.1.trans ((le_add_of_nonneg_right (NNReal.coe_nonneg ((wires).get j).weight)).trans_eq eq)
  have price := NativeOrdinaryTightRead.received P r saved i _ _ hist book.ordered j tail head logged seen from_ to_
    tight fund.2.2 fund.2.1
  refine ⟨opening,?_,price⟩
  have limit := (add_le_add fund.2.1 paid).trans_eq eq
  obtain reversed|forward := ordered book.ordered hist.order logged seen same
  · exact reversed.1.le.trans limit
  have different : tail.reading.address≠head.reading.address := by
    intro equal
    have aw : (tree).name mark tail.reading.address=tail.handle := Option.some.inj namedA
    have bw : (tree).name mark head.reading.address=head.handle := Option.some.inj namedB
    have handleEq : tail.handle=head.handle := aw.symm.trans ((congrArg ((tree).name mark) equal).trans bw)
    obtain ⟨past,act,rest,whole,c,called,idx,heq⟩ := book.observed
    subst i
    have valid := ((NativeOrdinaryCallbackRuntime.install P r saved c.memo.1).call
      (act.val-(NativeOrdinaryDistributedAgenda.offsets P).get k) c.memo.2 c.before.1.mail).1.valid
    rw [eq_of_heq heq] at valid
    exact same (unique_by NativePhysicalCalendar.Sample.handle valid.1.1 logged seen handleEq)
  let b := NativeOrdinaryWriters.batch graph (pts).site wires root j
  let target := NativeOrdinaryWriters.event root ((wires).get j).head
  let amount := (dist (point tail.handle):ℝ)+(((wires).get j).weight:ℝ)
  have installed : b∈(business).batches := List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  have addressed : tail.reading.event.address=((wires).get j).tail.val := idA.trans (congrArg Fin.val from_)
  have original : tail.snapshot.direct ((wires).get j).tail=some (dist (point tail.handle)) := by
    rw [←from_,←snapA]
    exact fund.2.2
  have donor := ExteriorWrites.direct_source b tail.reading.event tail.snapshot (dist (point tail.handle))
    (by change PhysicalBusiness.Donor.direct ((wires).get j).tail.val=.direct tail.reading.event.address;rw [addressed]) original
  let row := (b.rows[1]'(by simp [b,NativeOrdinaryWriters.batch]))
  have stated : RegisteredReceivers.intended (dist (point tail.handle)) row=some (target,amount) := by
    simp [row,b,NativeOrdinaryWriters.batch,RegisteredReceivers.intended,target,amount,PhysicalBusiness.Phase.offset]
  have emit := certified.literal tail logged b installed _ donor row (List.getElem_mem ..) target amount stated
  have at_ : (loc).ports.destination target=((wires).get j).head := NativeOrdinaryWriters.destination root 0 source_ _
  rw [at_,←to_,addrB] at emit
  let offer := ProxyCalendar.emit tail.reading.event target amount (fun _ => tail.reading.cut head.reading.address)
  have raw := certified.scalar.received_bound head seen offer emit forward.2 rfl
    (show offer.destination=head.reading.event.address from (congrArg Fin.val to_).symm.trans
      (hist.actual head seen).2.1.symm)
  obtain ⟨lo,hi,position⟩ := certified.placed tail logged
  have cut := (NativeCappedScalarOrder.bound _ position head.reading.address different).trans limit
  apply raw.trans (max_le opening ?_)
  change (if tail.reading.event.root=target.root then max amount (tail.reading.cut head.reading.address).endpoint else amount)≤_
  split
  · exact max_le eq.le cut
  · exact eq.le

end UndirectedSSSP.NativeOrdinaryWireDeadlines
