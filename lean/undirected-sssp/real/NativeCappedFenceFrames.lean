import NativeCappedFenceFrame

/-! Thread a single live split mask through the actual list of clipped
calendar frames. Every surviving item remains ordered and current at
the pause boundary, ready for the next invocation. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedFenceFrames

open scoped NNReal
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdProgram (Loop)
open NativeColdOrder (Item Acc Service)
open NativeColdIntervals (Range)
open NativeColdPivot (Directory)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativeCappedPartitionStep (Idle)
open NativeCappedFenceSweep (Bank Needs Run Visit Result Outside Protect Good Following Inside area)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I M : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (c : Children G pts m) (d : Directory h m) (need : Needs h m M)

structure Ready (scope : Range h) (items : List (Item M h m)) (cuts : Index h → Prop) : Prop where
  ordered : items.Pairwise (fun p q => Following (area d p) (area d q))
  inside : ∀p∈items,Inside scope.first.val (scope.last.val+1) (area d p)
  good : ∀p∈items,Good d need cuts p

theorem frames (scope : Range h) (services : (f : Frame w) → Service A T g h m M) (fs : List (Frame w))
    (laws : ∀f∈fs,NativeCappedFenceFrame.Local slots d need f (services f)) (s : Loop A T g h m M) (cuts : Index h → Prop)
    (bank : Bank slots s.physical cuts) (input : Ready d need scope s.items cuts) :
    let out := NativeCappedProgram.frames slots leaders c d services fs s
    ∃next,Bank slots out.physical next ∧ Protect scope.first.val (scope.last.val+1) cuts next ∧ Ready d need scope out.items next := by
  induction fs generalizing s cuts with
  | nil => exact ⟨cuts,bank,fun _ _ present => present,input⟩
  | cons f fs ih =>
    let seed : Acc A T g h m M := ⟨s.physical,s.opened,[],0,0,0,0⟩
    let op := NativeColdForce.step (T:=T) (g:=g) slots leaders c d f
    let actual := NativeCappedSweep.sweep op d (services f) s.items seed
    obtain ⟨middle,rows,progress⟩ := NativeCappedFenceFrame.sweep slots leaders c d need f (services f)
      (laws f List.mem_cons_self) s.items scope.first.val (scope.last.val+1) seed cuts bank input.ordered input.inside input.good
    have equal : actual.reverse.reverse=rows := by
      have logs : actual.reverse=rows.reverse++[] := progress.records
      simp [logs]
    let next : Loop A T g h m M := ⟨NativeColdProgram.fee actual.state (1+s.items.length+actual.served+actual.reverse.reverse.length),
      actual.opened,actual.reverse.reverse⟩
    have ready : Ready d need scope next.items middle := by
      change Ready d need scope actual.reverse.reverse middle
      rw [equal];exact ⟨progress.sorted,progress.bounded,progress.good⟩
    obtain ⟨final_,ok,keep,finished⟩ := ih (fun v e => laws v (List.mem_cons_of_mem _ e)) next middle progress.bank ready
    exact ⟨final_,ok,fun r outside live => keep r outside (progress.protect r outside live),finished⟩

end UndirectedSSSP.NativeCappedFenceFrames
