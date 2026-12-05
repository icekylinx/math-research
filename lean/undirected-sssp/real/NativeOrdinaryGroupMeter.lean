import NativeOrdinaryPacketContinuation
import NativeOrdinaryGroupLifetime

noncomputable section
namespace UndirectedSSSP.NativeOrdinaryGroupMeter
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeColdProgram (Group Program Saved Local Loop retain fresh fee Window)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeClockGaps (Anchors)
open NativeClockMachine (Frame Visit Parent)
open NativeOrdinaryContinuationWork (Work Event)
open NativeCappedKernel (Visitor)
open NativeClockPhysical (Path)
open MarkTree (Site)
open OriginalOutput (Graph)
set_option quotPrecheck false
set_option maxHeartbeats 600000
variable {n m b : Nat} (P : Input n m b) (r : Packet P) (saved : r∈rows P)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "ticks" => NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r)
variable {A T V I Deposit : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
  {h k : Nat} {full t : MarkTree.Tree ℝ}
variable (slots : Handles A h) (leaders : Array (NativeSplitBlocks.Index h))
  (business : Visitor A T full h) (g : Group G pts h (Program G pts h k) t) (path : Path full t)
local notation "Mem" => Local h g.count (NativeCappedChildService.Memo g)
local notation "S" => State A T full h
local notation "atFrame" => NativeOrdinaryExteriorHistory.frame P r saved

variable (deliver : Deposit→State A T full h→State A T full h)

theorem charged (xs : List (Nat×Deposit)) (ordered : (xs.map Prod.fst).Sublist (List.range ticks))
    (opening : ℝ) (s : S) (wide : g.width≤(plan).width) (nn : 0≤g.reserve) :
    let w := (NativeOrdinaryPacketContinuation.run P r saved slots leaders business g path deliver
      xs (some (fresh (k+1) (.inr g) opening)) s).2
    (NativeOrdinaryGroupLifetime.operations w:ℝ)*g.width≤4*(g.reserve+3*g.width)+2*(xs.length:ℝ)*g.width := by
  obtain ⟨tests,setup,emitted,probes⟩ :=
    NativeOrdinaryPacketContinuation.charged P r saved slots leaders business g path deliver xs ordered opening s wide nn
  exact NativeOrdinaryGroupLifetime.combine _ xs.length g.width g.reserve g.positive tests setup emitted probes

end UndirectedSSSP.NativeOrdinaryGroupMeter
