import NativeCappedProbeLedger

/-! Read the exact child invocations of the capped residual scan.
The retained memo and the physical state here are the arguments of the
native child call, including all earlier siblings' writes. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedCallTrace
open NativeColdOrder (Acc Service Item hot)
open NativeColdProgram (Loop fee)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdPivot (Directory)
open NativeCappedSweep (Step)
open NativeClockMachine (Frame)
open NativeColdIntervals (Range)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
open scoped NNReal

structure Call (A T M : Type) (tree : MarkTree.Tree ℝ) (h m : Nat) where
  index : Fin (m+1)
  memo : M
  before : State A T tree h

variable {A T M : Type} (step : Step A T tree h m) (d : Directory h m) (serve : Service A T tree h m M)

def scan : Nat → Range h → Acc A T tree h m M → List (Call A T M tree h m)
  | 0,_,_ => []
  | n+1,r,a =>
    let out := step r a.opened a.state
    let next := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
    match out.pivot with
    | none => []
    | some p =>
      let child := d.bounds.get p.index
      let leftCalls := if e : r.first.val<child.first.val then scan n (NativeColdIntervals.left r child e) next else []
      let head := if e : r.first.val<child.first.val then NativeCappedSweep.scan step d serve n (NativeColdIntervals.left r child e) next else next
      let mid := hot serve p.index (serve.first p) head
      let tail := if e : child.last.val<r.last.val then scan n (NativeColdIntervals.right r child e) mid else []
      leftCalls ++ ⟨p.index,serve.first p,head.state⟩::tail

def sweep : List (Item M h m) → Acc A T tree h m M → List (Call A T M tree h m)
  | [],_ => []
  | .cold r::xs,a =>
    scan step d serve (NativeColdOrder.length r) r a ++ sweep xs (NativeCappedSweep.scan step d serve (NativeColdOrder.length r) r a)
  | .hot i memo::xs,a => ⟨i,memo,a.state⟩::sweep xs (hot serve i memo a)

def frame (xs : List (Item M h m)) (bits : Vector Bool (m+1)) (s : State A T tree h) :=
  sweep step d serve xs ⟨s,bits,[],0,0,0,0⟩

variable [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (c : NativeGapRelease.Children G pts m)
variable (services : Frame w → Service A T tree h m M)

def frames : List (Frame w) → Loop A T tree h m M → List (Frame w × Call A T M tree h m)
  | [],_ => []
  | f::fs,s =>
    let rule := NativeColdForce.step slots leaders c d f
    let local_ := frame rule d (services f) s.items s.opened s.physical
    let out := NativeCappedProbeLedger.advance slots leaders c d services ⟨s,{}⟩ f
    local_.map (fun hit => (f,hit)) ++ frames fs out.current

end UndirectedSSSP.NativeCappedCallTrace
