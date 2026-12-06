import NativeOrdinaryPacketContinuation
import NativeOrdinaryProgramWidth

/-! Root-grid costs of a retained ordinary child. The state and memo
projection of the metered interpreter is exactly the indexed execution.
The prepared code determines the unit and the reserve used by the bill. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPacketLedger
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

def next (k : Nat) (p : Program G pts h k t) (j : Nat) (d : D) (old : S × Option (Saved k p)) :
    S × Option (Saved k p) :=
  let live := send d old.1
  match old.2 with
  | none => (live,none)
  | some mem => NativeCappedKernel.run slots leaders business k p (win j) path mem live

def execute (k : Nat) (p : Program G pts h k t) (es : List (Nat×D)) (old : S × Option (Saved k p)) :=
  es.foldl (fun acc input => next P r saved slots leaders business path send k p input.1 input.2 acc) old

local notation "plain" => execute P r saved slots leaders business path send

def meter : (k : Nat) → (p : Program G pts h k t) → List (Nat×D) → S × Option (Saved k p) →
    (S × Option (Saved k p)) × Work
  | 0,p,es,old => (plain 0 p es old,{})
  | k+1,.inl p,es,old => (plain (k+1) (.inl p) es old,{})
  | _+1,.inr g,es,old => NativeOrdinaryPacketContinuation.run P r saved slots leaders business g path send es old.2 old.1

local notation "charge" => meter P r saved slots leaders business path send

theorem exact (k : Nat) (p : Program G pts h k t) (es : List (Nat×D)) (old : S × Option (Saved k p)) :
    (charge k p es old).1=plain k p es old := by
  cases k with
  | zero => rfl
  | succ k =>
    cases p with
    | inl => rfl
    | inr g =>
      induction es generalizing old with
      | nil => rfl
      | cons d xs ih =>
        rcases old with ⟨s,_|mem⟩
        · exact ih (send d.2 s,none)
        · let out := NativeOrdinaryPacketContinuation.tick P r saved slots leaders business g path d.1 mem (send d.2 s)
          exact ih out.result

def Paid (calls : Nat) (a : Work) : (k : Nat) → {t : MarkTree.Tree ℝ} → Program G pts h k t → Prop
  | 0,_,_ => a={}
  | _+1,_,.inl _ => a={}
  | _+1,_,.inr g => a.tests≤calls ∧ (a.setup:ℝ)*g.width≤g.reserve+3*g.width ∧
    (a.emitted:ℝ)*g.width≤2*(g.reserve+3*g.width) ∧
    (a.probes:ℝ)*g.width≤g.reserve+3*g.width+(calls:ℝ)*g.width

theorem paid (k : Nat) (p : Program G pts h k t) (xs : List (Nat×D))
    (es : (xs.map Prod.fst).Sublist (List.range ticks)) (opening : ℝ) (s : S)
    (wide : NativeOrdinaryProgramWidth.Fits (plan).width k p) (name : Site t→Option A)
    (shape : NativeCappedShape.Shape slots leaders k p name) :
    Paid xs.length (charge k p xs (s,some (fresh k p opening))).2 k p := by
  cases k with
  | zero => rfl
  | succ k =>
    cases p with
    | inl => rfl
    | inr g =>
      exact NativeOrdinaryPacketContinuation.charged P r saved slots leaders business g path send xs es opening s
        wide.1 shape.1.nonnegative

end UndirectedSSSP.NativeOrdinaryPacketLedger
