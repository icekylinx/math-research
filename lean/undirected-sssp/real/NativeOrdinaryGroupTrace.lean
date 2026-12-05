import NativeOrdinaryGroupCalls
import NativeOrdinaryPacketContinuation

/-! Extract the tested prices from one actual group execution, including its last call. -/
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

local notation "one" => NativeOrdinaryPacketContinuation.tick P r saved slots leaders business g path
local notation "execute" => NativeOrdinaryPacketContinuation.run P r saved slots leaders business g path deliver
local notation "drive" => NativeOrdinaryContinuationWork.drive P r saved g.width g.positive g.reserve

def events : List (Nat×Deposit)→Option Mem→S→List Event
  | [],_,_ => []
  | _::_,none,_ => []
  | (j,d)::xs,some mem,s =>
    let step := one j mem (deliver d s)
    (j,some step.price)::events xs step.result.2 step.result.1

local notation "trace" => events P r saved slots leaders business g path deliver

def calls (xs : List (Nat×Deposit)) (mem : Option Mem) (s : S) := (trace xs mem s).map Prod.fst

theorem subset (xs : List (Nat×Deposit)) (mem : Option Mem) (s : S) :
    (calls P r saved slots leaders business g path deliver xs mem s).Sublist (xs.map Prod.fst) := by
  induction xs generalizing mem s with
  | nil => exact .slnil
  | cons z xs ih =>
    obtain ⟨j,d⟩ := z
    cases mem with
    | none => exact List.nil_sublist _
    | some mem =>
      let step := one j mem (deliver d s)
      exact List.Sublist.cons_cons j (ih step.result.2 step.result.1)

private theorem exhausted (xs : List (Nat×Deposit)) (s : S) :
    (execute xs none s).2={} ∧ trace xs none s=[] := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons z xs ih => exact ⟨(ih (deliver z.2 s)).1,rfl⟩

theorem replay (xs : List (Nat×Deposit)) (mem : Mem) (s : S) :
    (execute xs (some mem) s).2=drive (trace xs (some mem) s) mem.cursor := by
  induction xs generalizing mem s with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨j,d⟩ := z
    let step := one j mem (deliver d s)
    change NativeOrdinaryContinuationWork.add step.visit (execute xs step.result.2 step.result.1).2 =
      drive ((j,some step.price)::trace xs step.result.2 step.result.1) mem.cursor
    cases lookup : step.result.2 with
    | none =>
      obtain ⟨zero,empty⟩ := exhausted P r saved slots leaders business g path deliver xs step.result.1
      rw [zero,empty]
      rfl
    | some next =>
      rw [ih next step.result.1,
        NativeOrdinaryPacketContinuation.cursor P r saved slots leaders business g path j mem (deliver d s) next lookup]
      rfl

end UndirectedSSSP.NativeOrdinaryGroupCalls
