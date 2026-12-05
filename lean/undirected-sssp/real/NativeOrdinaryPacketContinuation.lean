import NativeOrdinaryContinuationWork
import NativeCappedChildService
import NativeOrdinaryPacketService

/-! Execute the actual recursive split-bank kernel on incoming packet
visits and meter its exterior group's calls. The first key is refreshed
from the live split bank after deposits; later calls retain their memo.
The time and work proof extracts its input stream from that execution. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPacketContinuation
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

structure Step (X M : Type) (w : ℝ) where
  result : X × Option M
  visit : Visit w
  price : ℝ

def tick (j : Nat) (old : Mem) (s : S) : Step S Mem g.width :=
  let parent := Parent.localCell (atFrame j)
  let latest := NativeCappedProgram.refresh g.range old.cursor old.first parent.lo s
  let visit := NativeClockMachine.enter g.width g.positive g.reserve parent old.cursor (fun _ => some latest.1)
  let live := fee s (1+latest.2+visit.tested+visit.setup+visit.probes)
  let service := NativeCappedChildService.dispatch slots leaders g business path
  let end_ := NativeCappedProgram.frames slots leaders g.gaps g.directory service visit.frames ⟨live,old.opened,old.items⟩
  let cache : Option Mem := if retain visit.saved then some ⟨latest.1,visit.saved,end_.opened,end_.items⟩ else none
  ⟨(end_.physical,cache),visit,latest.1⟩

local notation "one" => tick P r saved slots leaders business g path

theorem kernel (j : Nat) (old : Mem) (s : S) :
    (one j old s).result=NativeCappedKernel.run slots leaders business (k+1) (.inr g)
      ⟨_,.localCell (atFrame j)⟩ path old s := rfl

theorem price (j : Nat) (old : Mem) (s : S) :
    (one j old s).visit=NativeClockMachine.enter g.width g.positive g.reserve (.localCell (atFrame j))
      old.cursor (fun _ => some (one j old s).price) := rfl

theorem cursor (j : Nat) (old : Mem) (s : S) (next : Mem) (held : (one j old s).result.2=some next) :
    next.cursor=(one j old s).visit.saved := by
  let v := (one j old s).visit
  change (if retain v.saved then some _ else none)=some next at held
  split at held
  · obtain rfl := Option.some.inj held
    rfl
  · contradiction

variable (deliver : Deposit→State A T full h→State A T full h)

def run : List (Nat×Deposit)→Option Mem→S→(S×Option Mem)×Work
  | [],cache,s => ((s,cache),{})
  | (_,d)::xs,none,s => run xs none (deliver d s)
  | (j,d)::xs,some mem,s =>
    let opened := one j mem (deliver d s)
    let rest := run xs opened.result.2 opened.result.1
    (rest.1,NativeOrdinaryContinuationWork.add opened.visit rest.2)

local notation "execute" => run P r saved slots leaders business g path deliver
local notation "meter" => NativeOrdinaryContinuationWork.drive P r saved g.width g.positive g.reserve

theorem observed (xs : List (Nat×Deposit)) (mem : Mem) (s : S) :
    ∃es : List Event,(es.map Prod.fst).Sublist (xs.map Prod.fst) ∧
      (execute xs (some mem) s).2=meter es mem.cursor := by
  induction xs generalizing mem s with
  | nil => exact ⟨[],.slnil,rfl⟩
  | cons input xs ih =>
    obtain ⟨j,d⟩ := input
    let step := one j mem (deliver d s)
    let e : Event := (j,some step.price)
    have seen : step.visit=NativeClockMachine.enter g.width g.positive g.reserve (.localCell (atFrame j)) mem.cursor
        (fun _ => e.2) := rfl
    change ∃es,(es.map Prod.fst).Sublist (j::xs.map Prod.fst) ∧
      NativeOrdinaryContinuationWork.add step.visit (execute xs step.result.2 step.result.1).2=meter es mem.cursor
    cases lookup : step.result.2 with
    | none =>
      refine ⟨[e],List.Sublist.cons_cons j (List.nil_sublist _),?_⟩
      have spent (ls : List (Nat×Deposit)) (st : S) : (execute ls none st).2={} := by
        induction ls generalizing st with
        | nil => rfl
        | cons row _ prev => exact prev _
      have done_ := spent xs step.result.1
      rw [done_,seen]
      rfl
    | some next =>
      obtain ⟨es,subset,accurate⟩ := ih next step.result.1
      refine ⟨e::es,List.Sublist.cons_cons j subset,?_⟩
      rw [accurate,cursor P r saved slots leaders business g path j mem (deliver d s) next lookup]
      change NativeOrdinaryContinuationWork.add step.visit (meter es step.visit.saved)=_
      rw [seen]
      rfl

theorem charged (xs : List (Nat×Deposit)) (ordered : (xs.map Prod.fst).Sublist (List.range ticks))
    (opening : ℝ) (s : S) (wide : g.width≤(plan).width) (nn : 0≤g.reserve) :
    let work := (execute xs (some (fresh (k+1) (.inr g) opening)) s).2
    work.tests≤xs.length ∧ (work.setup:ℝ)*g.width≤g.reserve+3*g.width ∧
      (work.emitted:ℝ)*g.width≤2*(g.reserve+3*g.width) ∧
      (work.probes:ℝ)*g.width≤g.reserve+3*g.width+(xs.length:ℝ)*g.width := by
  obtain ⟨es,sub,actual⟩ := observed P r saved slots leaders business g path deliver xs (fresh (k+1) (.inr g) opening) s
  have len : es.length≤xs.length := by simpa only [List.length_map] using sub.length_le
  have work := NativeOrdinaryContinuationWork.cold P r saved g.width g.positive g.reserve es (sub.trans ordered) wide nn
  dsimp only
  rw [actual]
  exact ⟨work.1.trans len,work.2.1,work.2.2.1,work.2.2.2.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) g.positive.le) _)⟩

end UndirectedSSSP.NativeOrdinaryPacketContinuation
