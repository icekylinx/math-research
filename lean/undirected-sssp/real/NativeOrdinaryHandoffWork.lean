import NativeOrdinaryHandoff
import NativeBucketQueries

/-! Meter exterior handoffs against irreversible physical retirement. The
whole history of one installed child can traverse each installed outgoing row
at most once, even when the service is resumed with more deposits. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryHandoffWork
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

local notation "sent" => NativeOrdinaryHandoff.prepare P r saved i
local notation "exec" => NativeOrdinaryPacketService.execute P r saved i
local notation "E" => NativeOrdinaryExteriorRows.entries P r i

def potential (archive : List sample) :=
  (archive.map (fun z => ((directory_).get z.handle).length)).sum

theorem atMost (archive : List sample) (unique : (archive.map NativePhysicalCalendar.Sample.handle).Nodup) :
    potential P r saved i archive≤(E).length := by
  let charge (k : Fin K) := ((directory_).get k).length
  have all := NativeBucketQueries.bucket_volume (fun e : Issued => NativeSubatomBusinessRows.handle local_ conn src 0 e.tail) E
  change (∑k : Fin K,charge k)=(E).length at all
  rw [←all]
  change (archive.map (charge ∘ NativePhysicalCalendar.Sample.handle)).sum≤_
  rw [←List.map_map,←List.sum_toFinset _ unique]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem batch (old next : List sample)
    (ordered : next=NativeOrdinaryArchiveReceipts.fresh old next++old) :
    (sent old next).length+potential P r saved i old≤potential P r saved i next := by
  let charge := NativeOrdinaryHandoff.price P r i
  let visit := fun (z : sample) => match z.before.direct z.handle with
    | none => [] | some value => ((directory_).get z.handle).map (fun d => charge d value)
  have cost (zs : List sample) : (zs.flatMap visit).length≤potential P r saved i zs := by
    induction zs with
    | nil => simp [potential]
    | cons z zs ih =>
      have one : (visit z).length≤((directory_).get z.handle).length := by
        dsimp only [visit];split <;> simp
      change (visit z++zs.flatMap visit).length≤((directory_).get z.handle).length+potential P r saved i zs
      rw [List.length_append];exact Nat.add_le_add one ih
  calc _ ≤ potential P r saved i (NativeOrdinaryArchiveReceipts.fresh old next)+potential P r saved i old :=
            Nat.add_le_add_right (cost _) _
       _ = potential P r saved i next := by
         conv_rhs => rw [ordered]
         simp [potential]

def bill (lo : ℝ) (events : List (Nat×List Rec)) : Nat :=
  let publish := sent
  let run := step_
  let update (pair : Session×Nat) (e : Nat×List Rec) :=
    let next := run pair.1 (frame e.1) (e.2.map Receipt.toSeed)
    (next,pair.2+(publish pair.1.state.samples next.state.samples).length)
  (events.foldl update (begin_ lo (plan).cap,0)).2

theorem history (lo : ℝ) (events : List (Nat×List Rec)) :
    bill P r saved i lo events≤(E).length := by
  let update (pair : Session×Nat) (e : Nat×List Rec) :=
    let next := step_ pair.1 (frame e.1) (e.2.map Receipt.toSeed)
    (next,pair.2+(sent pair.1.state.samples next.state.samples).length)
  let feasible := fun (st : Session) => PhysicalBusiness.Feasible G P.source point st.state.store.machine.body.physical.direct
  have run (xs : List (Nat×List Rec)) (st : Session×Nat) (ok : ready st.1) (safe : feasible st.1)
      (budget : st.2≤potential P r saved i st.1.state.samples) :
      let out := xs.foldl update st
      ready out.1 ∧ out.2≤potential P r saved i out.1.state.samples := by
    induction xs generalizing st with
    | nil => exact ⟨ok,budget⟩
    | cons x xs ih =>
      let next := step_ st.1 (frame x.1) (x.2.map Receipt.toSeed)
      have ordered := (NativeOrdinaryHandoff.order P r saved i st.1 x.1 x.2 ok safe).1
      have paid := batch P r saved i _ _ ordered
      have bound : st.2+(sent st.1.state.samples next.state.samples).length≤potential P r saved i next.state.samples := by
        change (sent st.1.state.samples next.state.samples).length+potential P r saved i st.1.state.samples≤potential P r saved i next.state.samples at paid
        omega
      exact ih (update st x) (NativeOrdinaryService.step_valid local_ conn src 0 4 (by decide) q pos span st.1 _ _ ok)
        (NativeOrdinaryServiceSound.step local_ conn src 0 4 (by decide) q pos span roads st.1 _ x.2 ok safe) bound
  have result := run events (begin_ lo (plan).cap,0) ⟨⟨List.nodup_nil,fun _ h => by cases h⟩,rfl,rfl⟩
    (fun _ _ h => by cases h) (Nat.zero_le _)
  exact result.2.trans (atMost P r saved i _ result.1.1.1)

end UndirectedSSSP.NativeOrdinaryHandoffWork
