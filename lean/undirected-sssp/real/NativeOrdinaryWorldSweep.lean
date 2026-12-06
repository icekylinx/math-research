import NativeCappedProbeCounts

/-! The residual split-bank traversal with a state passed through every
callback. A proposal sent by a left sibling is visible to right-sibling
probes. Specializing to the original physical state recovers the capped
kernel's exact sweep, including its counters and residual intervals. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWorldSweep
open NativeColdIntervals (Range)
open NativeColdPivot (Directory Pivot)
open NativeColdOrder (Item)
variable {A S M : Type} {h k : Nat}

structure Driver (A S M : Type) (h k : Nat) where
  child : Directory h k
  probe : Range h→Vector Bool (k+1)→S→S × Vector Bool (k+1) × Option (Pivot A h k)
  start : Pivot A h k→M
  visit : Fin (k+1)→M→S→S × Option M

structure Acc (S M : Type) (h k : Nat) where
  state : S
  opened : Vector Bool (k+1)
  reverse : List (Item M h k) := []
  probes : Nat := 0
  starts : Nat := 0
  served : Nat := 0
  exhausted : Nat := 0

variable (d : Driver A S M h k)

def hot (i : Fin (k+1)) (m : M) (s : Acc S M h k) : Acc S M h k :=
  let out := d.visit i m s.state
  let keep := match out.2 with | none => s.reverse | some v => .hot i v::s.reverse
  {s with state:=out.1,reverse:=keep,served:=s.served+1}

def scan : Nat→Range h→Acc S M h k→Acc S M h k
  | 0,r,s => {s with reverse:=.cold r::s.reverse,exhausted:=s.exhausted+1}
  | fuel+1,r,s =>
    let out := d.probe r s.opened s.state
    let next := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1}
    match out.2.2 with
    | none => {next with reverse:=.cold r::s.reverse}
    | some p =>
      let c := d.child.bounds.get p.index
      let opened := {next with starts:=s.starts+1}
      let left := if before : r.first.val<c.first.val then scan fuel (NativeColdIntervals.left r c before) opened else opened
      let middle := hot d p.index (d.start p) left
      if later : c.last.val<r.last.val then scan fuel (NativeColdIntervals.right r c later) middle else middle

def sweep : List (Item M h k)→Acc S M h k→Acc S M h k
  | [],s => s
  | .cold r::xs,s => sweep xs (scan d (NativeColdOrder.length r) r s)
  | .hot i m::xs,s => sweep xs (hot d i m s)

variable {T : Type} {t : MarkTree.Tree ℝ}
local notation "State" => NativeColdPhysical.State A T t h
local notation "Old" => NativeColdOrder.Acc A T t h k M
variable (step : NativeCappedSweep.Step A T t h k) (directory : Directory h k)
  (callbacks : NativeColdOrder.Service A T t h k M)

def native : Driver A State M h k := ⟨directory,fun r tags st =>
  let p := step r tags st
  (p.physical,p.opened,p.pivot),callbacks.first,callbacks.visit⟩

def lift (s : Old) : Acc State M h k := ⟨s.state,s.opened,s.reverse,s.probes,s.starts,s.served,s.exhausted⟩

local notation "driver" => native step directory callbacks

theorem hot_native (i : Fin (k+1)) (m : M) (s : Old) :
    hot driver i m (lift s)=lift (NativeColdOrder.hot callbacks i m s) := rfl

theorem scan_native (fuel : Nat) (r : Range h) (s : Old) :
    scan driver fuel r (lift s)=lift (NativeCappedSweep.scan step directory callbacks fuel r s) := by
  induction fuel generalizing r s with
  | zero => rfl
  | succ fuel ih =>
    let p := step r s.opened s.state
    cases selected : p.pivot with
    | none =>
      simp only [scan,NativeCappedSweep.scan,native,lift,show (step r s.opened s.state).pivot=none from selected]
    | some pivot =>
      let c := directory.bounds.get pivot.index
      let next := {s with state:=p.physical,opened:=p.opened,probes:=s.probes+1,starts:=s.starts+1}
      let left := if before : r.first.val<c.first.val then NativeCappedSweep.scan step directory callbacks fuel (NativeColdIntervals.left r c before) next else next
      let sub := if before : r.first.val<c.first.val then scan driver fuel (NativeColdIntervals.left r c before) (lift next) else lift next
      have same : sub=lift left := by
        dsimp only [sub,left];split
        · exact ih _ _
        · rfl
      let mid := NativeColdOrder.hot callbacks pivot.index (callbacks.first pivot) left
      simp only [scan,NativeCappedSweep.scan,native,show (step r s.opened s.state).pivot=some pivot from selected,lift]
      change (if later : c.last.val<r.last.val then scan driver fuel (NativeColdIntervals.right r c later) (hot driver pivot.index (callbacks.first pivot) sub) else hot driver pivot.index (callbacks.first pivot) sub)=lift (if later : c.last.val<r.last.val then NativeCappedSweep.scan step directory callbacks fuel (NativeColdIntervals.right r c later) mid else mid)
      rw [same,hot_native]
      split
      · exact ih _ mid
      · rfl

theorem sweep_native (xs : List (Item M h k)) (s : Old) :
    sweep driver xs (lift s)=lift (NativeCappedSweep.sweep step directory callbacks xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | hot i m => simp only [sweep,NativeCappedSweep.sweep,hot_native,ih]
    | cold r => simp only [sweep,NativeCappedSweep.sweep,scan_native,ih]

end UndirectedSSSP.NativeOrdinaryWorldSweep
