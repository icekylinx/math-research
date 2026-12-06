import NativeOrdinaryPacketLedger

/-! Couple the actual numbered ordinary writer with the root calendar
meter on the positive piece child. Both projections receive the same
attained exterior deposits and return the same physical bank and memo. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPacketAccount
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryService (Receipt Seed)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option pp.maxSteps 3000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P) (i : Fin (r.2.tail.length+1))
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

def deposit (xs : List Rec) (s : S) : S := (xs.map Receipt.toSeed).foldl (NativeOrdinaryService.offer slot) s

local notation "send" => deposit P r saved i
local notation "kernel" => NativeOrdinaryPacketLedger.execute P r saved slot (code).leaders visitor ⟨id,id⟩ send (code).depth (code).program
local notation "meter" => NativeOrdinaryPacketLedger.meter P r saved slot (code).leaders visitor ⟨id,id⟩ send (code).depth (code).program

def measured (lo : ℝ) (events : List (Nat×List Rec)) :=
  let initial := begin_ lo (plan).cap
  meter events (initial.state,initial.cache)

private theorem correspondence (event : Nat×List Rec) (old : Session) (good : ready old) :
    let out := step_ old (frame event.1) (event.2.map Receipt.toSeed)
    (out.state,out.cache)=NativeOrdinaryPacketLedger.next P r saved slot (code).leaders visitor ⟨id,id⟩ send
      (code).depth (code).program event.1 event.2 (old.state,old.cache) := by
  let live := send event.2 old.state
  have samples (xs : List (Seed K)) (s : S) : (xs.foldl (NativeOrdinaryService.offer slot) s).samples=s.samples := by
    induction xs generalizing s with
    | nil => rfl
    | cons a _ ih => exact ih _
  have same : live.samples=old.state.samples := samples _ _
  have balance : NativeOrdinaryMeteredJob.Balance graph (pts).site wires root 0 source_ addr live.samples old.counts := same.symm ▸ good.2
  dsimp only
  unfold NativeOrdinaryService.step NativeOrdinaryService.advance NativeOrdinaryPacketLedger.next
  cases hc : old.cache with
  | none => rfl
  | some mem =>
    let w : NativeColdProgram.Window := ⟨some (q:ℝ),.localCell (frame event.1)⟩
    exact (NativeOrdinaryMeteredJob.actual graph (pts).site wires root 0 source_ names addr slot directory (code).leaders
      (code).program w mem live old.counts balance).1

theorem executed (lo : ℝ) (events : List (Nat×List Rec)) :
    let physical := NativeOrdinaryPacketService.execute P r saved i lo events
    (measured P r saved i lo events).1=(physical.state,physical.cache) := by
  let initial := begin_ lo (plan).cap
  let update := fun (st : Session) (e : Nat×List Rec) => step_ st (frame e.1) (e.2.map Receipt.toSeed)
  have follow (xs : List (Nat×List Rec)) (st : Session) (ok : ready st) :
      kernel xs (st.state,st.cache)=((xs.foldl update st).state,(xs.foldl update st).cache) := by
    induction xs generalizing st with
    | nil => rfl
    | cons a xs ih =>
      let next := update st a
      have safe : ready next := NativeOrdinaryService.step_valid local_ conn src 0 4 (by decide) q pos span st (frame a.1) _ ok
      have eq := correspondence P r saved i a st ok
      exact (congrArg (kernel xs) eq.symm).trans (ih next safe)
  have equal := (NativeOrdinaryPacketLedger.exact P r saved slot (code).leaders visitor ⟨id,id⟩ send (code).depth (code).program
    events (initial.state,initial.cache)).trans (follow events initial ⟨⟨List.nodup_nil,fun _ h => by cases h⟩,rfl,rfl⟩)
  dsimp only
  change (meter events (initial.state,initial.cache)).1=_
  rw [equal]
  have fold (xs : List (Nat×List Rec)) (st : Session) :
      xs.foldl update st = (((xs.map (fun e => (frame e.1,e.2))).map (fun e => (e.1,e.2.map Receipt.toSeed))).foldl
        (fun u e => step_ u e.1 e.2) st) := by
    induction xs generalizing st with
    | nil => rfl
    | cons a xs ih => exact ih (update st a)
  exact congrArg (fun st : Session => (st.state,st.cache)) (fold events initial)

theorem charged (lo : ℝ) (events : List (Nat×List Rec))
    (chronological : (events.map Prod.fst).Sublist (List.range
      (NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r)))) :
    NativeOrdinaryPacketLedger.Paid events.length (measured P r saved i lo events).2 (code).depth (code).program :=
  NativeOrdinaryPacketLedger.paid P r saved slot (code).leaders visitor ⟨id,id⟩ send (code).depth (code).program events
    chronological lo (begin_ lo (plan).cap).state
    (NativeOrdinaryProgramWidth.ordinary local_ conn src 0 4 (by decide) q pos span) names
    (Classical.choice (NativeOrdinaryService.shape local_ conn src 0 4 (by decide) q pos span))

end UndirectedSSSP.NativeOrdinaryPacketAccount
