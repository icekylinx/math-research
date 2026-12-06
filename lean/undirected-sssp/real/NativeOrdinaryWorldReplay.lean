import NativeOrdinaryWorldProjection
import NativeOrdinaryPieceGeometry
import NativeOrdinaryDistributedCallBounds

/-! A ticket calls each child at most once. Its observed mailbox state
therefore determines one physical callback per child for this ticket.
The single-piece capped sweep with these callbacks reproduces every actual
counter and residual interval in the shared execution. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWorldReplay
open NativeOrdinaryWorldSweep (Acc Driver)
open NativeOrdinaryWorldCalls (Call)
open NativeOrdinaryDistributedSweep (Shared Cache Memo driver)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
open NativeOrdinaryWorldEffects (Drops)
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeCappedWaitingScan (Drop)
set_option quotPrecheck false
set_option maxHeartbeats 800000
variable {X K : Type} [DecidableEq K] (key : X→K)
private def multiplicity (a : K) (xs : List X) := (xs.map fun x => if key x=a then 1 else 0).sum
private theorem found (x : X) (xs : List X) (present : x∈xs) : 0<multiplicity key (key x) xs := by
  induction xs with
  | nil => contradiction
  | cons y xs ih =>
    rcases List.mem_cons.mp present with rfl|tail
    · simp [multiplicity]
    · have yes := ih tail
      change 0<(if key y=key x then 1 else 0)+multiplicity key (key x) xs
      omega

theorem read (xs : List X) (x : X) (present : x∈xs) (once : multiplicity key (key x) xs≤1) :
    xs.find? (fun y => decide (key y=key x))=some x := by
  induction xs with
  | nil => contradiction
  | cons y xs ih =>
    change (if key y=key x then 1 else 0)+multiplicity key (key x) xs≤1 at once
    rcases List.mem_cons.mp present with rfl|tail
    · simp
    · have rest := found key x xs tail
      have diff : key y≠key x := by intro eq;rw [ite_eq_left eq] at once;omega
      simp [List.find?,diff,ih tail (by omega)]

variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "S" => Shared P
local notation "M" => Memo P r saved
local notation "k" => r.2.tail.length
local notation "Q" => NativeOrdinaryWorldBanks.Physical P r.1
local notation "d" => driver P r saved
local notation "plan" => NativeBranchPieceScan.compile P r saved
def view (u : Shared P) := u.banks.read r.1

def callbacks (j : Nat) (log : List (Call S M k)) :
    NativeColdOrder.Service (Fin n) (Fin n) (.vertex false) (NativeBranchPieceAccess.height P r.1) k M := by
  classical
  refine ⟨(d j).start,fun i mem state => ?_⟩
  exact match log.find? (fun c => decide (c.memo.1=mem.1)) with
    | none => (state,none)
    | some c => if state=view P r c.before then
        Prod.map (view P r) id ((d j).visit i mem c.before)
      else (state,none)

theorem decreases (j : Nat) (log : List (Call S M k)) (i : Fin (k+1)) (mem : M) (s : Q) :
    Drop s ((callbacks P r saved j log).visit i mem s).1 := by
  classical
  dsimp only [callbacks]
  split
  · exact Drop.id _
  · split
    · rename_i eq
      rw [eq]
      exact NativeOrdinaryWorldEffects.deposits P _ _ r.1
    · exact Drop.id _

local notation "W" => NativeBranchPieceAccess.height P r.1
local notation "step" => fun (j : Nat) => NativeColdForce.step (T:=Fin n) (g:=.vertex false) (plan).slots #[] (plan).gaps (plan).child (NativeOrdinaryExteriorHistory.frame P r saved j)

theorem exact_ (j : Nat) (old : Cache P r saved) (world : S)
    (once : ∀i : Fin (k+1),((NativeOrdinaryDistributedCalls.calls P r saved j old world).map (fun c => if c.memo.1=i then 1 else 0)).sum≤1) :
    let log := NativeOrdinaryDistributedCalls.calls P r saved j old world
    let cb := callbacks P r saved j log
    let start : Acc S M W k := ⟨world,old.opened,[],0,0,0,0⟩
    let physical : NativeColdOrder.Acc (Fin n) (Fin n) (.vertex false) W k M := ⟨view P r world,old.opened,[],0,0,0,0⟩
    NativeOrdinaryWorldProjection.project (view P r) (NativeOrdinaryWorldSweep.sweep (d j) old.items start)=
      NativeOrdinaryWorldSweep.lift (NativeCappedSweep.sweep (step j) (plan).child cb old.items physical) := by
  intro log cb start physical
  let projected := fun area tags st => let out := (step j) area tags st; (out.physical,out.opened,out.pivot)
  have actual (area tags st) : projected area tags (view P r st)=Prod.map (view P r) id ((d j).probe area tags st) := by
    dsimp only [projected,view,driver,Prod.map]
    rw [NativeOrdinaryWorldBanks.written];rfl
  have same (c : Call S M k) (held : c∈log) :
      cb.visit c.index c.memo (view P r c.before)=Prod.map (view P r) id ((d j).visit c.index c.memo c.before) := by
    classical
    have matching := read (fun (t : Call S M k) => t.memo.1) log c held (once c.memo.1)
    simp only [cb,callbacks,matching,ite_true]
  have exact_ := NativeOrdinaryWorldProjection.swept (d j) (view P r) projected cb.visit actual old.items start same
  exact exact_.trans (NativeOrdinaryWorldSweep.sweep_native (step j) (plan).child cb old.items physical)

end UndirectedSSSP.NativeOrdinaryWorldReplay
