import NativeColdProgram

/-! A state law maintained by every real pivot and recursive child visit
survives the rank-ordered scan, including the state returned from its
left remainder, the selected child, and the right remainder in turn. -/

noncomputable section
namespace UndirectedSSSP.NativeColdPreserve

open scoped NNReal
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeColdIntervals (Range)
open NativeColdPivot (Directory)
open NativeClockMachine (Frame)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open NativeColdOrder (Item Service Acc scan sweep hot)
open NativeColdProgram (Loop fee)
open OriginalOutput (Graph)

variable {A T V I M : Type} [DecidableEq A]
variable {G : Graph V ℝ≥0 I} {points : Anchors A V}
variable (slots : Handles A h) (c : Children G points m) (d : Directory h m) {w : ℝ} (f : Frame w)
variable (P : State A T g h → Prop) (service : Service A T g h m M)

def Pivots := ∀r tags s,P s → P (NativeColdPivot.step slots c d f r tags s).physical
def Visits := ∀i cache s,P s → P (service.visit i cache s).1

omit [DecidableEq A] in
private theorem serviced (visit : Visits P service) (i : Fin (m+1)) (cache : M) (s : Acc A T g h m M)
    (old : P s.state) : P (hot service i cache s).state := visit i cache s.state old

theorem scanned (pivot : Pivots slots c d f P) (visit : Visits P service) (fuel : Nat) (r : Range h)
    (s : Acc A T g h m M) (old : P s.state) : P (scan slots c d f service fuel r s).state := by
  induction fuel generalizing r s with
  | zero => exact old
  | succ fuel ih =>
    let out := NativeColdPivot.step slots c d f r s.opened s.state
    have done : P out.physical := pivot r s.opened s.state old
    cases chosen : out.pivot with
    | none =>
      simp only [scan,show (NativeColdPivot.step slots c d f r s.opened s.state).pivot=none from chosen]
      exact done
    | some p =>
      let child := d.bounds.get p.index
      let next := {s with state:=out.physical,opened:=out.opened,probes:=s.probes+1,starts:=s.starts+1}
      let left := if before : r.first.val<child.first.val then scan slots c d f service fuel (NativeColdIntervals.left r child before) next else next
      let middle := hot service p.index (service.first p) left
      have first : P left.state := by
        dsimp only [left];split
        · exact ih _ next done
        · exact done
      have last : P middle.state := serviced P service visit p.index (service.first p) left first
      simp only [scan,show (NativeColdPivot.step slots c d f r s.opened s.state).pivot=some p from chosen]
      split
      · exact ih _ middle last
      · exact last

theorem swept (pivot : Pivots slots c d f P) (visit : Visits P service) (items : List (Item M h m))
    (s : Acc A T g h m M) (old : P s.state) : P (sweep slots c d f service items s).state := by
  induction items generalizing s with
  | nil => exact old
  | cons item tail ih =>
    cases item with
    | cold r => exact ih _ (scanned slots c d f P service pivot visit _ r s old)
    | hot i cache => exact ih _ (serviced P service visit i cache s old)

theorem framed (pivot : Pivots slots c d f P) (visit : Visits P service) (items : List (Item M h m))
    (tags : Vector Bool (m+1)) (s : State A T g h) (old : P s) :
    P (NativeColdOrder.frame slots c d f service items tags s).1.state :=
  swept slots c d f P service pivot visit items ⟨s,tags,[],0,0,0,0⟩ old

theorem frames (services : (f : Frame w) → Service A T g h m M)
    (pivots : ∀ f : Frame w,Pivots slots c d f P)
    (visits : ∀f,Visits P (services f)) (charged : ∀s n,P s → P (fee s n))
    (fs : List (Frame w)) (s : Loop A T g h m M) (old : P s.physical) :
    P (NativeColdProgram.frames slots c d services fs s).physical := by
  induction fs generalizing s with
  | nil => exact old
  | cons f fs ih =>
    apply ih
    exact charged _ _ (framed slots c d f P (services f) (pivots f) (visits f) s.items s.opened s.physical old)

end UndirectedSSSP.NativeColdPreserve
