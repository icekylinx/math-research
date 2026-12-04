import NativeColdObservation

/-! A rank-ordered range scan accepts the ordinary or final-cell pivot
policy. Both policies retain the same physical accumulator while the left
remainder, pivot child and right remainder run in that precise order. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedSweep

open NativeColdIntervals (Range Within)
open NativeColdPivot (Directory Result)
open NativeColdPhysical (State)
open NativeColdOrder (Item Service Acc hot length)

abbrev Step (A T : Type) (g : MarkTree.Tree ℝ) (h m : Nat) :=
  Range h → Vector Bool (m+1) → State A T g h → Result A T g h m

variable {A T M : Type} (step : Step A T g h m) (d : Directory h m) (service : Service A T g h m M)

def scan : Nat → Range h → Acc A T g h m M → Acc A T g h m M
  | 0,r,s => {s with reverse:=.cold r::s.reverse,exhausted:=s.exhausted+1}
  | fuel+1,r,s =>
    let out := step r s.opened s.state
    let next := {s with state:=out.physical,opened:=out.opened,probes:=s.probes+1}
    match out.pivot with
    | none => {next with reverse:=.cold r::s.reverse}
    | some p =>
      let child := d.bounds.get p.index
      let opened := {next with starts:=s.starts+1}
      let left := if before : r.first.val<child.first.val then scan fuel (NativeColdIntervals.left r child before) opened else opened
      let middle := hot service p.index (service.first p) left
      if after_ : child.last.val<r.last.val then scan fuel (NativeColdIntervals.right r child after_) middle else middle

def sweep : List (Item M h m) → Acc A T g h m M → Acc A T g h m M
  | [],s => s
  | .cold r::xs,s => sweep xs (scan step d service (length r) r s)
  | .hot i cache::xs,s => sweep xs (hot service i cache s)

def frame (xs : List (Item M h m)) (tags : Vector Bool (m+1)) (s : State A T g h) :
    Acc A T g h m M × List (Item M h m) :=
  let out := sweep step d service xs ⟨s,tags,[],0,0,0,0⟩
  (out,out.reverse.reverse)

def Positioned := ∀r tags s p,(step r tags s).pivot=some p → Within r (d.bounds.get p.index)

theorem finishes (fit : Positioned step d) (fuel : Nat) (r : Range h) (s : Acc A T g h m M) (enough : length r≤fuel) :
    (scan step d service fuel r s).exhausted=s.exhausted := by
  induction fuel generalizing r s with
  | zero => unfold length at enough;omega
  | succ fuel ih =>
    let out := step r s.opened s.state
    cases chosen : out.pivot with
    | none => simp [scan,show (step r s.opened s.state).pivot=none from chosen]
    | some p =>
      let child := d.bounds.get p.index
      let next := {s with state:=out.physical,opened:=out.opened,probes:=s.probes+1,starts:=s.starts+1}
      have sub := NativeColdOrder.excludes r child (fit r s.opened s.state p chosen)
      let left := if before : r.first.val<child.first.val then scan step d service fuel (NativeColdIntervals.left r child before) next else next
      let middle := hot service p.index (service.first p) left
      have first : left.exhausted=s.exhausted := by
        dsimp only [left];split
        · rename_i before;apply (ih _ _ (by have := sub.1 before;omega)).trans;rfl
        · rfl
      simp only [scan,show (step r s.opened s.state).pivot=some p from chosen]
      split
      · rename_i after_
        exact (ih (NativeColdIntervals.right r child after_) middle (by have := sub.2 after_;omega)).trans first
      · exact first

theorem complete (fit : Positioned step d) (xs : List (Item M h m)) (s : Acc A T g h m M) :
    (sweep step d service xs s).exhausted=s.exhausted := by
  induction xs generalizing s with
  | nil => rfl
  | cons item tail ih => cases item with
    | cold r => exact (ih _).trans (finishes step d service fit (length r) r s le_rfl)
    | hot i cache => exact ih (hot service i cache s)

variable (P : State A T g h → Prop)
variable (law : ∀r tags s,P s → P (step r tags s).physical) (visits : NativeColdPreserve.Visits P service)
include law visits

theorem scanned (fuel : Nat) (r : Range h) (s : Acc A T g h m M) (valid : P s.state) :
    P (scan step d service fuel r s).state := by
  induction fuel generalizing r s with
  | zero => exact valid
  | succ fuel ih =>
    let out := step r s.opened s.state
    have done_ := law r s.opened s.state valid
    cases chosen : out.pivot with
    | none =>
      simp only [scan,show (step r s.opened s.state).pivot=none from chosen];exact done_
    | some p =>
      let child := d.bounds.get p.index
      let next := {s with state:=out.physical,opened:=out.opened,probes:=s.probes+1,starts:=s.starts+1}
      let left := if before : r.first.val<child.first.val then scan step d service fuel (NativeColdIntervals.left r child before) next else next
      let middle := hot service p.index (service.first p) left
      have before : P left.state := by
        dsimp only [left];split
        · exact ih _ next done_
        · exact done_
      have body : P middle.state := visits _ _ left.state before
      simp only [scan,show (step r s.opened s.state).pivot=some p from chosen]
      split
      · exact ih _ middle body
      · exact body

theorem preserved (xs : List (Item M h m)) (s : Acc A T g h m M) (valid : P s.state) :
    P (sweep step d service xs s).state := by
  induction xs generalizing s with
  | nil => exact valid
  | cons item tail ih => cases item with
    | cold r => exact ih _ (scanned step d service P law visits (length r) r s valid)
    | hot i cache => exact ih _ (visits i cache s.state valid)

end UndirectedSSSP.NativeCappedSweep
