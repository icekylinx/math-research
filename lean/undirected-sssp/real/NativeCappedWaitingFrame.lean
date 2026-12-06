import NativeCappedWaitingScan

/-! Each failed probe in one capped frame debits one full width.
The range credit and unused adjacent-gap bank telescope across the
actual ranked sweep. No charge depends on the number of skipped
children or on a preassigned number of unsuccessful probes. -/

noncomputable section
set_option maxHeartbeats 1500000
namespace UndirectedSSSP.NativeCappedWaitingFrame

open scoped NNReal
open NativeColdIntervals (Range)
open NativeColdOrder (Acc Item Service hot length)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdPivot (Directory)
open NativeClockMachine (Frame)
open NativeGapRelease (Children bank)
open NativeClockGaps (Anchors)
open NativeCappedWaitingPotential (unit total value atCap)
open NativeCappedWaitingScan (balance Drop Move)
open NativeCappedFinalRoster (Piece raw area Isolated)
open NativeCappedFenceSweep (Bank Needs)
open NativeCappedSpatial (MemoOK)
open NativeColdProgram (Loop)
open NativeCappedEffects (Band)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I M : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {zone : Range h}
variable (bands : NativeColdBands.Children zone m) (c : Children G pts m) (f : Frame w)
variable (slots : Handles A h) (leaders : Array (Index h)) (d : Directory h m) (indexed : ∀i,d.bounds.get i=bands.row i)
variable (serve : Service A T full h m M) (visits : ∀i memo s,Drop s (serve.visit i memo s).1)
include indexed visits

theorem sweep (xs : List (Piece M m)) (a : Acc A T full h m M) (apart : Isolated xs)
    (cold : ∀p∈xs,∀x,NativeCappedFinalRoster.coldArea p x → a.opened.get x=false)
    (started : ∀x,a.state.store.machine.reached (c.anchor.get x)≤f.nominal+w) :
    let b := NativeCappedSweep.sweep (NativeColdForce.step slots leaders c d f) d serve (xs.map (raw bands)) a
    balance bands c f b≤balance bands c f a+total bands c (atCap f a.state) w f.nominal (xs.map (raw bands)) := by
  induction xs generalizing a with
  | nil => simp [NativeCappedSweep.sweep,total]
  | cons p xs ih =>
    let mid := NativeCappedFrameState.step bands slots leaders c d f serve p a
    have head : Move bands c f (area p) (value bands c (atCap f a.state) w f.nominal (raw bands p)) a mid := by
      cases p with
      | hot i memo =>
        have visit := NativeCappedWaitingScan.child bands c f serve visits i memo a
        exact ⟨visit.drop,fun _ _ => rfl,visit.paid⟩
      | cold i j ord =>
        rw [raw,NativeCappedWaitingPotential.span]
        exact NativeCappedWaitingScan.scan bands c f serve visits slots leaders d indexed _ i j ord a
          (cold _ List.mem_cons_self) le_rfl started
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp apart
    have after_ := ih mid rest (fun q member x inside => (head.outside x (fun atP => before q member x atP
      (NativeCappedFinalRoster.included q x inside))).trans (cold q (List.mem_cons_of_mem p member) x inside))
      (fun x => (congrFun head.drop.reached _).le.trans (started x))
    have lower := NativeCappedWaitingPotential.mono bands c (head.drop.capped f) (le_refl f.nominal) (w:=w) (xs.map (raw bands))
    have h := head.paid
    have eq : NativeCappedSweep.sweep (NativeColdForce.step slots leaders c d f) d serve ((p::xs).map (raw bands)) a=
        NativeCappedSweep.sweep (NativeColdForce.step slots leaders c d f) d serve (xs.map (raw bands)) mid := by cases p <;> rfl
    dsimp only;rw [eq]
    simp only [List.map_cons,total,List.sum_cons] at h lower after_ ⊢
    linarith

omit indexed in
theorem frame (owns : Fin (m+1) → A → Prop) (named : ∀i,owns i (c.anchor.get i))
    (need : Needs h m M) (pre post : MemoOK A M m) (P : State A T full h → Prop)
    (law : NativeCappedFrontierFrame.Laws bands slots leaders c d f owns need pre post serve P)
    (s : Loop A T full h m M) (mask : Index h → Prop) (bank_ : Bank slots s.physical mask)
    (fences : NativeCappedFenceFrames.Ready d need zone s.items mask)
    (stock : NativeCappedCheckpoint.Stored bands owns pre s.opened s.items s.physical.store.machine.finished)
    (clock : NativeCappedFrontierFrames.All owns f.slice.lower s.physical)
    (old : P s.physical) (started : ∀x,s.physical.store.machine.reached (c.anchor.get x)≤f.nominal+w) :
    let o := NativeCappedSweep.frame (NativeColdForce.step slots leaders c d f) d serve s.items s.opened s.physical
    (NativeCappedProbeCounts.cold o.2:ℝ)*w+total bands c (atCap f o.1.state) w (f.nominal+w) o.2+bank c w o.1.opened≤
      total bands c (atCap f s.physical) w f.nominal s.items+bank c w s.opened := by
  obtain ⟨xs,encoded,stored⟩ := stock
  let a : Acc A T full h m M := ⟨s.physical,s.opened,[],0,0,0,0⟩
  let o := NativeCappedSweep.frame (NativeColdForce.step slots leaders c d f) d serve s.items s.opened s.physical
  have prior : NativeCappedSavedRoster.Valid owns pre xs a := fun i => (NativeCappedCheckpoint.same owns _ i _ a).mp (stored i)
  have cold := NativeCappedSavedRoster.one prior
  have apart := NativeCappedSavedRoster.exclusive xs (fun i => NativeCappedSavedRoster.length _ (prior i))
  have pay := sweep bands c f slots leaders d law.scan.indexed serve visits xs a apart (by
    intro p mem x hit
    cases p with
    | cold i j ord => exact (cold _ mem x hit).1
    | hot => contradiction) started
  have front : NativeCappedBandFrontier.Frontier owns f (m+1) o.1.state := by
    change NativeCappedBandFrontier.Frontier owns f (m+1) (NativeCappedSweep.sweep _ _ _ s.items a).state
    rw [encoded]
    have sorted := fences.ordered
    rw [encoded,List.pairwise_map] at sorted
    apply (NativeCappedFrontierFrame.sweep bands slots leaders c d f owns need _ _ serve P law xs 0 a mask bank_ cold
      (fun p member => fences.good _ (encoded ▸ List.mem_map_of_mem member)) sorted (fun _ _ => Nat.zero_le _) ?_ ?_ old).1
    · intro i _ absent
      have good := prior i
      rw [NativeCappedSavedRoster.absent xs i absent] at good;exact good.2
    · intro i v here;simpa only [NativeCappedBandFrontier.boundary,Nat.not_lt_zero,ite_false] using clock i v here
  obtain ⟨ys,result,valid⟩ := NativeCappedFrameState.frame bands slots leaders c d law.scan.indexed f owns pre post
    law.local_ law.scan.local_ serve law.scan.returned law.resume_ xs s.opened s.physical prior
  rw [←encoded] at result valid pay
  have debit := NativeCappedWaitingPotential.capped_debit bands c owns named f law.scan.inside post ys o.1 valid front
  change o.2=ys.map (raw bands) at result
  rw [←result] at debit
  change total bands c (atCap f o.1.state) w f.nominal o.1.reverse+bank c w o.1.opened≤
    total bands c (atCap f s.physical) w f.nominal []+bank c w s.opened+total bands c (atCap f s.physical) w f.nominal s.items at pay
  have reverse := NativeCappedWaitingPotential.reverse bands c (atCap f o.1.state) w f.nominal o.1.reverse
  change total bands c (atCap f o.1.state) w f.nominal o.2=_ at reverse
  simp only [total,List.map_nil,List.sum_nil,zero_add] at pay
  change (NativeCappedProbeCounts.cold o.2:ℝ)*w+total bands c (atCap f o.1.state) w (f.nominal+w) o.2+bank c w o.1.opened≤_
  rw [debit,reverse]
  simpa only [total,add_comm (bank c w s.opened)] using pay

end UndirectedSSSP.NativeCappedWaitingFrame
