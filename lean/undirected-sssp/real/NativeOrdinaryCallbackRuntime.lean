import NativeOrdinaryMailbox
import NativeOrdinaryHandoffWork

/-! The concrete installed receiver, clipped child runtime and exterior
writer. Both the bank and the session carry erased preservation proofs,
so callbacks require only an agenda ordinal and persistent machine state. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryCallbackRuntime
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
set_option maxHeartbeats 400000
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

open NativeOrdinaryMailbox (Bank Routed Deposit)
local notation "cap" => NativeOrdinaryHandoffWork.potential P r saved i

structure Mail where
  bank : Bank P
  law : Routed P bank

def mailbox : Mail P := ⟨NativeOrdinaryMailbox.start P,NativeOrdinaryMailbox.started P⟩

structure Checkpoint (R : Type) (cert feasible : R→Prop) (balance : R→Nat) where
  resident : R
  valid : cert resident
  sound : feasible resident
  issued : Nat
  bounded : issued≤balance resident

abbrev Live := Checkpoint Session ready
  (fun st => PhysicalBusiness.Feasible G P.source point st.state.store.machine.body.physical.direct)
  (fun st => cap st.state.samples)

structure Driver (R B D : Type) where
  openAt : ℝ→R
  call : Nat→R→B→R × B × List D

abbrev Installed := Driver (Live P r saved i) (Mail P) (Deposit P)

def opening (lo : ℝ) : Live P r saved i where
  resident := begin_ lo (plan).cap
  valid := ⟨⟨List.nodup_nil,fun _ h => by cases h⟩,rfl,rfl⟩
  sound := fun _ _ h => by cases h
  issued := 0
  bounded := Nat.zero_le _

local notation "sample_" => NativePhysicalCalendar.Sample (Fin K) (Fin K) clock
local notation "Prop_" => NativeOrdinaryHandoff.Proposal n m
local notation "publish_" => NativeOrdinaryHandoff.prepare P r saved i

def continuation (run : Session→NativeClockMachine.Frame (plan).width→List Rec→Session)
    (implements : ∀st f ds,run st f ds=step_ st f (ds.map Receipt.toSeed))
    (emit : List sample_→List sample_→List Prop_) (quoted : emit=publish_)
    (j : Nat) (last : Live P r saved i) (box : Mail P) : Live P r saved i × Mail P × List (Deposit P) := by
  let f := frame j
  let input := NativeOrdinaryMailbox.receive P r i box.bank box.law f.slice.lower
  let next := run last.resident f input
  let props := emit last.resident.state.samples next.state.samples
  have work : next=step_ last.resident f (input.map Receipt.toSeed) := implements _ _ _
  have ok : ready next := work.symm ▸ NativeOrdinaryService.step_valid local_ conn src 0 4 (by decide) q pos span last.resident f (input.map Receipt.toSeed) last.valid
  have safe : PhysicalBusiness.Feasible G P.source point next.state.store.machine.body.physical.direct := work.symm ▸
    NativeOrdinaryServiceSound.step local_ conn src 0 4 (by decide) q pos span roads last.resident f input last.valid last.sound
  have price : ∀z∈props,OriginalOutput.OriginalWalk G P.source z.head z.price := by
    dsimp only [props]
    rw [quoted,work]
    exact NativeOrdinaryHandoff.certified P r saved i last.resident j input last.valid last.sound
  let ds := NativeOrdinaryMailbox.exportRows P props price
  have budget : last.issued+props.length≤cap next.state.samples := by
    have parts := (NativeOrdinaryHandoff.order P r saved i last.resident j input last.valid last.sound).1
    have bill := NativeOrdinaryHandoffWork.batch P r saved i _ _ parts
    change (publish_ last.resident.state.samples (step_ last.resident f (input.map Receipt.toSeed)).state.samples).length+
        cap last.resident.state.samples≤cap (step_ last.resident f (input.map Receipt.toSeed)).state.samples at bill
    rw [←work,←quoted] at bill
    change props.length+cap last.resident.state.samples≤cap next.state.samples at bill
    exact (Nat.add_le_add_right last.bounded _).trans ((Nat.add_comm _ _).le.trans bill)
  let cleared := NativeOrdinaryMailbox.clear P child box.bank
  let newBank := NativeOrdinaryMailbox.scatter P ds cleared
  exact (⟨next,ok,safe,last.issued+props.length,budget⟩,
    ⟨newBank,NativeOrdinaryMailbox.scattered P ds _ (NativeOrdinaryMailbox.cleared P child _ box.law)⟩,ds)

private theorem compiled (st : Session) (f : NativeClockMachine.Frame (plan).width) (ds : List Rec) :
    (NativeOrdinaryOnlineService.compile P r saved i).next st f ds = step_ st f (ds.map Receipt.toSeed) := rfl

def install : Installed P r saved i :=
  let engine := NativeOrdinaryOnlineService.compile P r saved i
  let sent := publish_
  ⟨opening P r saved i,continuation P r saved i engine.next (compiled P r saved i) sent rfl⟩

theorem charged (j : Nat) (last : Live P r saved i) (box : Mail P) :
    let (next,_,ds) := (install P r saved i).call j last box
    next.issued=last.issued+ds.length ∧ next.issued≤(NativeOrdinaryExteriorRows.entries P r i).length := by
  let out := (install P r saved i).call j last box
  refine ⟨?_,out.1.bounded.trans (NativeOrdinaryHandoffWork.atMost P r saved i _ out.1.valid.1.1)⟩
  simp only [install,continuation,NativeOrdinaryMailbox.exportRows,List.length_map,List.length_attach]

theorem resumed (j : Nat) (last : Live P r saved i) (box : Mail P) :
    let (next,_,_) := (install P r saved i).call j last box
    let input := NativeOrdinaryMailbox.receive P r i box.bank box.law (frame j).slice.lower
    next.resident=step_ last.resident (frame j) (input.map Receipt.toSeed) := rfl

end UndirectedSSSP.NativeOrdinaryCallbackRuntime
