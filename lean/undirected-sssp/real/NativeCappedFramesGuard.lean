import NativeCappedListGuard
import NativeCappedFrontierFrames

/-! Every child invocation of every actual group frame satisfies its clock and bank entry licenses. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedFramesGuard

open scoped NNReal
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockMachine (Frame)
open NativeColdOrder (Acc Service)
open NativeColdIntervals (Range)
open NativeColdPivot (Directory)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open NativeCappedFenceSweep (Bank Needs)
open NativeCappedSpatial (MemoOK)
open NativeCappedContacts (Chain)
open NativeCappedCheckpoint (Stored)
open NativeCappedFenceFrames (Ready)
open NativeColdProgram (Loop fee)
open NativeCappedFrontierFloor (Above)
open NativeCappedBandFrontier (Frontier boundary)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {full : MarkTree.Tree ℝ} {A T V I M : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {zone : Range h}
variable (bands : NativeColdBands.Children zone m) (slots : Handles A h) (leaders : Array (Index h))
variable (gaps : Children G pts m) (d : Directory h m) (owns : Fin (m+1) → A → Prop)
variable (need : Needs h m M) (valid : ℝ → MemoOK A M m) (services : (f : Frame w) → Service A T full h m M) (P : State A T full h → Prop)
variable (free : ∀(s : State A T full h) n,P s → P (fee s n))

open NativeCappedFrontierFrames (All)
variable (goal : Frame w → NativeCappedCallTrace.Call A T M full h m → Prop)
include free in
theorem frames (fs : List (Frame w)) (lo hi : ℝ) (chain : Chain lo hi (fs.map Frame.slice))
    (laws : ∀f∈fs,NativeCappedFrontierFrame.Laws bands slots leaders gaps d f owns need (valid f.slice.lower)
      (valid f.slice.rightCut.endpoint) (services f) P)
    (issued : ∀f∈fs,NativeCappedListGuard.Issued slots d f owns need (valid f.slice.lower) (services f) P (goal f)) (s : Loop A T full h m M) (mask : Index h → Prop)
    (bank : Bank slots s.physical mask) (fences : Ready d need zone s.items mask) (stock : Stored bands owns (valid lo) s.opened s.items s.physical.store.machine.finished)
    (clock : All owns lo s.physical) (old : P s.physical) :
    ∀e∈NativeCappedCallTrace.frames d slots leaders gaps services fs s,goal e.1 e.2 := by
  induction fs generalizing lo s mask with
  | nil => simp [NativeCappedCallTrace.frames]
  | cons f tail ih =>
    cases chain with
    | cons _ nextChain =>
      have law := laws f List.mem_cons_self
      obtain ⟨xs,raw,stored⟩ := stock
      let a : Acc A T full h m M := ⟨s.physical,s.opened,[],0,0,0,0⟩
      let out := NativeCappedSweep.frame (NativeColdForce.step slots leaders gaps d f) d (services f) s.items s.opened s.physical
      let next : Loop A T full h m M := ⟨fee out.1.state (1+s.items.length+out.1.served+out.2.length),out.1.opened,out.2⟩
      have before : NativeCappedSavedRoster.Valid owns (valid f.slice.lower) xs a := fun i => (NativeCappedCheckpoint.same owns _ i _ a).mp (stored i)
      have paid : Frontier owns f (m+1) out.1.state ∧ P out.1.state := by
        change Frontier owns f (m+1) (NativeCappedSweep.sweep _ _ _ s.items a).state ∧ P (NativeCappedSweep.sweep _ _ _ s.items a).state
        rw [raw]
        have ordered := fences.ordered
        rw [raw,List.pairwise_map] at ordered
        apply NativeCappedFrontierFrame.sweep bands slots leaders gaps d f owns need _ _ (services f) P law xs 0 a mask bank
          (NativeCappedSavedRoster.one before) _ ordered (fun _ _ => Nat.zero_le _) _ _ old
        · intro p seen;apply fences.good;rw [raw];exact List.mem_map_of_mem seen
        · intro i _ absent
          have had := before i
          rw [NativeCappedSavedRoster.absent xs i absent] at had;exact had.2
        · intro i b home
          simpa only [boundary,Nat.not_lt_zero,ite_false] using clock i b home
      have licensed : ∀e∈NativeCappedCallTrace.frame (NativeColdForce.step slots leaders gaps d f) d (services f) s.items s.opened s.physical,goal f e := by
        change ∀e∈NativeCappedCallTrace.sweep _ _ _ s.items a,goal f e
        rw [raw]
        have ordered := fences.ordered
        rw [raw,List.pairwise_map] at ordered
        apply NativeCappedListGuard.sweep bands slots leaders gaps d f owns need _ _ (services f) P law (goal f) (issued f List.mem_cons_self) xs 0 a mask bank
          (NativeCappedSavedRoster.one before) _ ordered (fun _ _ => Nat.zero_le _) _ _ old
        · intro p seen;apply fences.good;rw [raw];exact List.mem_map_of_mem seen
        · intro i _ absent
          have had := before i
          rw [NativeCappedSavedRoster.absent xs i absent] at had;exact had.2
        · intro i b home
          simpa only [boundary,Nat.not_lt_zero,ite_false] using clock i b home
      have valid_ : Stored bands owns (valid f.slice.rightCut.endpoint) next.opened next.items next.physical.store.machine.finished := by
        obtain ⟨ys,found,yes⟩ := NativeCappedFrameState.frame bands slots leaders gaps d law.scan.indexed f owns _ _ law.local_
          law.scan.local_ (services f) law.scan.returned law.resume_ xs s.opened s.physical before
        rw [←raw] at yes found
        exact ⟨ys,found,fun i => (NativeCappedCheckpoint.same owns _ i _ out.1).mpr (yes i)⟩
      obtain ⟨cm,ok,_,stays⟩ := NativeCappedFenceFrames.frames slots leaders gaps d need zone services [f]
        (fun v mem => by obtain rfl := List.mem_singleton.mp mem;exact ⟨law.scan.fences,law.fence⟩) s mask bank fences
      have later := ih _ nextChain (fun v mem => laws v (List.mem_cons_of_mem _ mem)) (fun v mem => issued v (List.mem_cons_of_mem _ mem)) next cm ok stays valid_
        (fun i b belongs => by change Above b f.slice.rightCut.endpoint out.1.state;simpa only [boundary,ite_eq_left i.isLt] using paid.1 i b belongs) (free _ _ paid.2)
      intro e present
      rcases List.mem_append.mp present with head|tail
      · obtain ⟨x,found,rfl⟩ := List.mem_map.mp head
        exact licensed x found
      · exact later e tail

end UndirectedSSSP.NativeCappedFramesGuard
