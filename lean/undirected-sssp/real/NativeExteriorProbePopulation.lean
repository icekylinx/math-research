import NativeCappedProbeCounts

/-! Re-entering a clipped frame can revisit a cold interval. Every
interval present at the start either contributes a surviving residual
or pays for at least one newly opened child. This charge uses the
actual physical sweep counters. -/
noncomputable section
namespace UndirectedSSSP.NativeExteriorProbePopulation
open scoped NNReal
open NativeColdOrder (Item Acc Service hot length)
open NativeColdIntervals (Range)
open NativeColdPivot (Directory)
open NativeCappedSweep (Step scan sweep)
open NativeCappedProbeCounts (cold)
open NativeClockMachine (Frame)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
variable {A T M : Type} (step : Step A T g h m) (d : Directory h m) (serve : Service A T g h m M)

theorem grow (fuel : Nat) (r : Range h) (a : Acc A T g h m M) :
    a.probes+(if fuel=0 then 0 else 1)≤(scan step d serve fuel r a).probes := by
  induction fuel generalizing r a with
  | zero => rfl
  | succ fuel ih =>
    let out := step r a.opened a.state
    cases hit : out.pivot with
    | none => simp [scan,show (step r a.opened a.state).pivot=none from hit]
    | some p =>
      let child := d.bounds.get p.index
      let start := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      let left := if yes : r.first.val<child.first.val then scan step d serve fuel (NativeColdIntervals.left r child yes) start else start
      let mid := hot serve p.index (serve.first p) left
      have one : a.probes+1≤left.probes := by
        dsimp only [left];split
        next yes => exact (Nat.le_add_right _ _).trans (ih _ start)
        next => exact le_rfl
      have middle : mid.probes=left.probes := rfl
      simp only [scan,show (step r a.opened a.state).pivot=some p from hit,Nat.succ_ne_zero,ite_false]
      split
      next yes =>
        exact one.trans (middle ▸ ((Nat.le_add_right _ _).trans (ih (NativeColdIntervals.right r child yes) mid)))
      next => exact one

theorem sweep_paid (xs : List (Item M h m)) (a : Acc A T g h m M) :
    a.probes+cold xs≤(sweep step d serve xs a).probes := by
  induction xs generalizing a with
  | nil => exact le_refl _
  | cons head tail ih =>
    cases head with
    | hot i memo => exact ih (hot serve i memo a)
    | cold r =>
      have nonempty : length r≠0 := by unfold length;omega
      have used := grow step d serve (length r) r a
      rw [ite_eq_right nonempty] at used
      have later := ih (scan step d serve (length r) r a)
      change a.probes+(cold tail+1)≤_
      exact ((Nat.add_right_comm a.probes (cold tail) 1).le.trans (Nat.add_le_add_right used _)).trans later

variable {V I : Type} [DecidableEq A] {G : OriginalOutput.Graph V ℝ≥0 I} {pts : Anchors A V}
  (slots : Handles A h) (leaders : Array (Index h)) (gaps : NativeGapRelease.Children G pts m) (f : Frame w)
omit step in
theorem actual (xs : List (Item M h m)) (bits : Vector Bool (m+1)) (s : NativeColdPhysical.State A T g h) :
    let finish := NativeCappedSweep.frame (NativeColdForce.step slots leaders gaps d f) d serve xs bits s
    cold xs≤cold finish.2+finish.1.starts := by
  have each := sweep_paid (NativeColdForce.step slots leaders gaps d f) d serve xs ⟨s,bits,[],0,0,0,0⟩
  have total := (NativeCappedProbeCounts.actual d serve slots leaders gaps f xs bits s).1
  change 0+cold xs≤(NativeCappedSweep.frame _ d serve xs bits s).1.probes at each
  omega

end UndirectedSSSP.NativeExteriorProbePopulation
