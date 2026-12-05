import NativeOrdinaryPacketLedger
import NativeOrdinaryGroupLifetime

noncomputable section
namespace UndirectedSSSP.NativeOrdinaryLifetimeLedger
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeColdProgram (Program Group Saved Window fresh)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeClockGaps (Anchors)
open NativeClockPhysical (Path)
open NativeCappedKernel (Visitor)
open NativeOrdinaryContinuationWork (Work)
open MarkTree (Site)
open OriginalOutput (Graph)
set_option quotPrecheck false
set_option maxHeartbeats 800000
variable {n m b : Nat} (P : Input n m b) (r : Packet P) (saved : r∈rows P)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "ticks" => NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r)
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved
variable {A T V I D : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
  {h : Nat} {t full : MarkTree.Tree ℝ}
variable (slots : Handles A h) (leaders : Array (NativeSplitBlocks.Index h)) (business : Visitor A T full h)
  (path : Path full t) (send : D→State A T full h→State A T full h)
local notation "S" => State A T full h
local notation "win" => (fun (j:Nat) => (⟨_,.localCell (frame j)⟩ : Window))

def Bound (calls : Nat) (a : Work) : (k : Nat) → {t : MarkTree.Tree ℝ} → Program G pts h k t → Prop
  | 0,_,_ => a={}
  | _+1,_,.inl _ => a={}
  | _+1,_,.inr g => (NativeOrdinaryGroupLifetime.operations a:ℝ)*g.width≤
      4*(g.reserve+3*g.width)+2*(calls:ℝ)*g.width

theorem ofPaid (calls : Nat) (a : Work) (k : Nat) (p : Program G pts h k t)
    (receipt : NativeOrdinaryPacketLedger.Paid calls a k p) : Bound calls a k p := by
  cases k with
  | zero => exact receipt
  | succ k =>
    cases p with
    | inl => exact receipt
    | inr g =>
      obtain ⟨tests,setup,emitted,probes⟩ := receipt
      exact NativeOrdinaryGroupLifetime.combine a calls g.width g.reserve g.positive tests setup emitted probes

theorem charged (k : Nat) (p : Program G pts h k t) (xs : List (Nat×D))
    (es : (xs.map Prod.fst).Sublist (List.range ticks)) (opening : ℝ) (s : S)
    (wide : NativeOrdinaryProgramWidth.Fits (plan).width k p) (name : Site t→Option A)
    (shape : NativeCappedShape.Shape slots leaders k p name) :
    Bound xs.length (NativeOrdinaryPacketLedger.meter P r saved slots leaders business path send
      k p xs (s,some (fresh k p opening))).2 k p :=
  ofPaid _ _ k p (NativeOrdinaryPacketLedger.paid P r saved slots leaders business path send k p xs es opening s wide name shape)

end UndirectedSSSP.NativeOrdinaryLifetimeLedger
