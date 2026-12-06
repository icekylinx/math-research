import NativeOrdinaryGroupTrace
import NativeOrdinaryGroupLifetime

/-! Charge only the entries before a group's memo disappears. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryGroupCalls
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

local notation "execute" => NativeOrdinaryPacketContinuation.run P r saved slots leaders business g path deliver
local notation "trace" => events P r saved slots leaders business g path deliver
local notation "actual" => calls P r saved slots leaders business g path deliver

theorem lifetime (xs : List (Nat×Deposit)) (ordered : (xs.map Prod.fst).Sublist (List.range ticks))
    (opening : ℝ) (s : S) (wide : g.width≤(plan).width) (nn : 0≤g.reserve) :
    let mem := fresh (k+1) (.inr g) opening
    let work := (execute xs (some mem) s).2
    (NativeOrdinaryGroupLifetime.operations work:ℝ)*g.width ≤
      4*(g.reserve+3*g.width)+2*((actual xs (some mem) s).length:ℝ)*g.width := by
  let mem : Mem := fresh (k+1) (.inr g) opening
  let es := trace xs (some mem) s
  have issued : (es.map Prod.fst).Sublist (List.range ticks) :=
    (subset P r saved slots leaders business g path deliver xs (some mem) s).trans ordered
  obtain ⟨tests,setup,emitted,probes⟩ :=
    NativeOrdinaryContinuationWork.cold P r saved g.width g.positive g.reserve es issued wide nn
  have combined := NativeOrdinaryGroupLifetime.combine _ es.length g.width g.reserve g.positive tests setup emitted probes
  change (NativeOrdinaryGroupLifetime.operations (execute xs (some mem) s).2:ℝ)*g.width ≤
    4*(g.reserve+3*g.width)+2*((es.map Prod.fst).length:ℝ)*g.width
  rw [List.length_map,replay P r saved slots leaders business g path deliver xs mem s]
  exact combined

end UndirectedSSSP.NativeOrdinaryGroupCalls
