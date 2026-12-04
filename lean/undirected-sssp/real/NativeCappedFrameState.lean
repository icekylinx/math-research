import NativeCappedSavedRoster

/-! A complete running frame preserves the concrete saved frontier.
Every unopened child still owns an untouched interval. Each parked
child keeps its own validated memo. Every unrepresented child is
fully retired on its actual handles. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedFrameState

open scoped NNReal
open NativeColdOrder (Acc Item Service hot length)
open NativeColdPhysical (State)
open NativeColdPivot (Directory Pivot)
open NativeColdIntervals (Range)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativeCappedEffects (Band)
open NativeCappedFinalRoster (Piece area total Isolated raw)
open NativeCappedSpatial (MemoOK Local Result Processed EqualAt Untouched Coherent)
open NativeCappedResidency (Returned Cold)
open NativeCappedSavedRoster (Valid Pre)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T M V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {zone : Range h} (bands : NativeColdBands.Children zone m)
variable (slots : Handles A h) (leaders : Array (Index h)) (gaps : NativeGapRelease.Children G pts m)
variable (d : Directory h m) (indices : ∀i,d.bounds.get i=bands.row i) (f : Frame w)
variable (owns : Fin (m+1) → A → Prop) (pre post : MemoOK A M m) (oldLocal : Local owns pre) (newLocal : Local owns post)
variable (serve : Service A T g h m M)

def step (p : Piece M m) (a : Acc A T g h m M) :=
  match raw bands p with
  | .cold r => NativeCappedSweep.scan (NativeColdForce.step slots leaders gaps d f) d serve (length r) r a
  | .hot i mem => hot serve i mem a

variable (activate : ∀p : Pivot A h m,f.slice.Contains p.key → ∀s : State A T g h,Untouched owns p.index s.store.machine.finished →
  Returned owns post p.index s (serve.visit p.index (serve.first p) s))
variable (resume_ : ∀i mem (s : State A T g h),pre i mem s.store.machine.finished → Returned owns post i s (serve.visit i mem s))
include indices newLocal activate resume_

theorem piece (p : Piece M m) (a : Acc A T g h m M) (ready : Pre owns pre p a) :
    Processed bands owns post (area p) a (step bands slots leaders gaps d f serve p a) := by
  cases p with
  | cold i j ord =>
    exact NativeCappedRangeState.scan bands slots leaders gaps d indices f owns post newLocal serve activate _ i j ord a ready le_rfl
  | hot i mem =>
    exact NativeCappedResidency.hot_ bands owns post serve i mem a ready.1 (resume_ i mem a.state ready.2)

include oldLocal
theorem sweep (xs : List (Piece M m)) (s : Acc A T g h m M) (apart : Isolated xs)
    (ready : ∀p∈xs,Pre owns pre p s) :
    Processed bands owns post (total xs) s
      (NativeCappedSweep.sweep (NativeColdForce.step slots leaders gaps d f) d serve (xs.map (raw bands)) s) := by
  induction xs generalizing s with
  | nil => exact NativeCappedSpatial.relabel bands owns post (NativeCappedSpatial.skip bands owns post s) (fun i => by simp [total])
  | cons p xs ih =>
    let mid := step bands slots leaders gaps d f serve p s
    have first := piece bands slots leaders gaps d indices f owns pre post newLocal serve activate resume_ p s (ready p List.mem_cons_self)
    obtain ⟨ahead,rest⟩ := List.pairwise_cons.mp apart
    have later := ih mid rest (fun q h => NativeCappedSavedRoster.localPre owns pre oldLocal q (ready q (List.mem_cons_of_mem _ h))
      (fun i where_ => NativeCappedSpatial.unchanged bands owns post first i (fun inside => ahead q h i inside where_)))
    have combined := NativeCappedSpatial.join bands owns post newLocal first later
      (fun i hit ⟨q,mem,there_⟩ => ahead q mem i hit there_)
      (u:=total (p::xs)) (fun i => by simp [total])
    cases p <;> exact combined

theorem frame (xs : List (Piece M m)) (bits : Vector Bool (m+1)) (s : State A T g h)
    (prior : Valid owns pre xs (⟨s,bits,[],0,0,0,0⟩ : Acc A T g h m M)) :
    let out := NativeCappedSweep.frame (NativeColdForce.step slots leaders gaps d f) d serve (xs.map (raw bands)) bits s
    ∃ys,out.2=ys.map (raw bands) ∧ Valid owns post ys out.1 := by
  let a : Acc A T g h m M := ⟨s,bits,[],0,0,0,0⟩
  let result := NativeCappedSweep.sweep (NativeColdForce.step slots leaders gaps d f) d serve (xs.map (raw bands)) a
  have apart := NativeCappedSavedRoster.exclusive xs (fun i => NativeCappedSavedRoster.length _ (prior i))
  obtain ⟨ys,finished⟩ := sweep bands slots leaders gaps d indices f owns pre post oldLocal newLocal serve activate resume_ xs a apart
    (NativeCappedSavedRoster.one prior)
  refine ⟨ys,?_,?_⟩
  · change result.reverse.reverse=ys.map (raw bands)
    have atEnd : result.reverse=(ys.map (raw bands)).reverse++[] := finished.records
    simp [atEnd]
  · intro i
    by_cases covered : total xs i
    · exact finished.valid i covered
    · obtain ⟨missing,same⟩ := finished.outside i covered
      have old := prior i
      rw [NativeCappedSavedRoster.absent xs i covered] at old
      rw [missing]
      exact ⟨same.1.trans old.1,fun x h => (same.2 x h).trans (old.2 x h)⟩

end UndirectedSSSP.NativeCappedFrameState
