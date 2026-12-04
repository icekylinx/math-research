import NativeBranchOpeningBudget
import NativeCappedProbeCounts

/-! Real positive packets run the physical split-bank sweep on their
persistent left-to-right list. The outer cap is the packet's registered
horizon, separate from the temporary right boundary of the present cell. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchPieceScan
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchPieceAccess (height)
open NativeColdIntervals (Range)
open NativeColdOrder (Item Service)
open NativeColdPhysical (State)
open NativeClockMachine (Frame)
variable {n m h : Nat} (P : Input n m h)
set_option quotPrecheck false
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
local notation "G" => NativeBranchCalendarGeometry.ofInput P

structure Plan (a : NativeBranchPieces.Piece P) (k : Nat) where
  slots : NativeColdOffers.Handles (Fin n) (height P a)
  gaps : NativeGapRelease.Children (OriginalSSSP.Graph P.edges) (NativeBranchPieceChildren.points n) k
  child : NativeColdPivot.Directory (height P a) k
  range : Range (height P a)
  width : ℝ
  positive : 0<width
  cap : ℝ

def compile : (r : Packet P) → r∈rows P → Plan P r.1 r.2.tail.length :=
  let windows := NativeBranchWindows.windows G
  let groups := NativeBareComponents.groups P.edges (NativeBranchDispatch.flags P)
  let ids := (NativeBareComponents.partition P.edges (NativeBranchDispatch.flags P)).2.owner
  let dir := NativeBranchPieceAccess.directory P
  let access := NativeBranchPieceAccess.handles P
  let all := Vector.ofFn (fun a : NativeBranchPieces.Piece P => (⟨a,access a⟩ :
    (a : NativeBranchPieces.Piece P) × NativeColdOffers.Handles (Fin n) (height P a)))
  let gaps := NativeBranchPieceChildren.build P
  fun r stored =>
    let pack := dir r
    let first := (pack.bounds.get 0).first
    let last := (pack.bounds.get (Fin.last r.2.tail.length)).last
    let caps := r.2.sites.flatMap (fun x => groups.get (ids.get x))
    let ymax := (caps.argmax (fun x => (windows.get x).endRank)).getD r.2.first
    let w := ((windows.get r.2.first).low:ℝ)/32
    let s := all.get r.1
    have typed : s.1=r.1 := congrArg Sigma.fst (Vector.getElem_ofFn (f:=fun a : NativeBranchPieces.Piece P =>
        (⟨a,NativeBranchPieceAccess.handles P a⟩ : (a : NativeBranchPieces.Piece P) × NativeColdOffers.Handles (Fin n) (height P a))) r.1.isLt)
    have active : 0<w := by
      have info := (NativeBranchPieceCalendars.members P stored r.2.first).mp List.mem_cons_self
      obtain ⟨_,bound,_,_⟩ := NativeBranchWindows.brackets G info.2.2
      have pos : 0<(windows.get r.2.first).low := by
        by_contra! no
        rw [show (NativeBranchWindows.windows G).get r.2.first=windows.get r.2.first from rfl,
          show (windows.get r.2.first).low=0 from le_antisymm no zero_le,mul_zero] at bound
        exact info.2.2.asymm bound
      exact div_pos (by exact_mod_cast pos) (by norm_num)
    ⟨typed ▸ s.2,gaps r,pack,⟨min first last,max first last,min_le_max⟩,w,active,(windows.get ymax).stop⟩

structure Cache (M : Type) (bank k : Nat) where
  opened : Vector Bool (k+1)
  items : List (Item M bank k)
  probes : Nat := 0
  starts : Nat := 0
  visits : Nat := 0

variable {P} {a : NativeBranchPieces.Piece P} {k : Nat} (p : Plan P a k)
local notation "H" => height P a

def fresh (M : Type) : Cache M H k := ⟨Vector.replicate (k+1) false,[.cold p.range],0,0,0⟩
def cell (now : ℝ) : Frame p.width := ⟨p.positive,p.cap,now,now,⟨now+p.width,false⟩⟩

theorem contains (now z : ℝ) : ((cell p now).slice).Contains z ↔ now≤z ∧ z<now+p.width ∧ z≤p.cap := by
  rw [NativeClockMachine.Frame.slice,NativeLocalCursor.cell_exact]
  simp only [cell,NativeClockMachine.Frame.active,NativeCuts.Cut.Admits,Bool.false_eq_true,↓reduceIte,not_le]
  tauto

variable {T M : Type} {g : MarkTree.Tree ℝ}

def tick (now : ℝ) (serve : (f : Frame p.width) → Service (Fin n) T g H k M)
    (mem : Cache M H k) (s : State (Fin n) T g H) : Cache M H k × State (Fin n) T g H :=
  let f := cell p now
  let done_ := NativeCappedSweep.frame (NativeColdForce.step p.slots #[] p.gaps p.child f) p.child
    (serve f) mem.items mem.opened s
  let acc := done_.1
  (⟨acc.opened,done_.2,mem.probes+acc.probes,mem.starts+acc.starts,mem.visits+acc.served⟩,
    NativeColdProgram.fee acc.state (1+mem.items.length+acc.served+done_.2.length))

theorem probes (now : ℝ) (serve : (f : Frame p.width) → Service (Fin n) T g H k M)
    (mem : Cache M H k) (s : State (Fin n) T g H) :
    let next := (tick p now serve mem s).1
    next.probes+mem.starts=mem.probes+next.starts+NativeCappedProbeCounts.cold next.items ∧
      next.starts+NativeSplitService.free next.opened=mem.starts+NativeSplitService.free mem.opened := by
  let f := cell p now
  let done_ := NativeCappedSweep.frame (NativeColdForce.step p.slots #[] p.gaps p.child f) p.child
    (serve f) mem.items mem.opened s
  obtain ⟨count,marks⟩ := NativeCappedProbeCounts.actual p.child (serve f) p.slots #[] p.gaps f mem.items mem.opened s
  change done_.1.probes=done_.1.starts+NativeCappedProbeCounts.cold done_.2 at count
  change done_.1.starts+NativeSplitService.free done_.1.opened=NativeSplitService.free mem.opened at marks
  change (mem.probes+done_.1.probes)+mem.starts=mem.probes+(mem.starts+done_.1.starts)+NativeCappedProbeCounts.cold done_.2 ∧
    (mem.starts+done_.1.starts)+NativeSplitService.free done_.1.opened=_
  omega

end UndirectedSSSP.NativeBranchPieceScan
