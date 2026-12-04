import NativeCappedResidency

/-! A real range probe either keeps the original cold block or separates
it into the two genuine residual intervals and one activated child.
After any clipped frame every unretired child still has its own cold
or hot record. The result includes the changes to the shared book. -/

noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeCappedRangeState

open scoped NNReal
open NativeColdIntervals (Range Within)
open NativeColdOrder (Acc Service hot length)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdPivot (Directory Pivot)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativeCappedEffects (Band)
open NativeCappedSpatial (Processed EqualAt MemoOK Local Untouched)
open NativeCappedResidency (Cold Returned)
open NativeCappedClosure (Before After)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T M V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {zone : Range h} (bands : NativeColdBands.Children zone m)
variable (slots : Handles A h) (leaders : Array (Index h)) (gaps : NativeGapRelease.Children G pts m)
variable (d : Directory h m) (indices : ∀i,d.bounds.get i=bands.row i) (f : Frame w)
variable (owns : Fin (m+1) → A → Prop) (ok : MemoOK A M m) (local_ : Local owns ok)
variable (serve : Service A T g h m M)
variable (activate : ∀p : Pivot A h m,f.slice.Contains p.key → ∀s : State A T g h,Untouched owns p.index s.store.machine.finished →
  Returned owns ok p.index s (serve.visit p.index (serve.first p) s))
include local_ activate indices

theorem scan (fuel : Nat) (i j : Fin (m+1)) (ord : i.val≤j.val) (a : Acc A T g h m M)
    (cold : ∀x,Band i j x → Cold owns x a) (enough : length (bands.span i j ord)≤fuel) :
    Processed bands owns ok (Band i j) a
      (NativeCappedSweep.scan (NativeColdForce.step slots leaders gaps d f) d serve fuel (bands.span i j ord) a) := by
  induction fuel generalizing i j a with
  | zero => unfold length at enough;omega
  | succ fuel ih =>
    let r := bands.span i j ord
    change length r≤fuel+1 at enough
    let step_ : NativeCappedSweep.Step A T g h m := NativeColdForce.step slots leaders gaps d f
    let out := step_ r a.opened a.state
    change Processed bands owns ok (Band i j) a (NativeCappedSweep.scan step_ d serve (fuel+1) r a)
    have effects := NativeCappedMarks.actual slots gaps d f leaders r a.opened a.state
    have flags : NativeCappedMarks.Flags a.opened out := effects.2
    have leaves : out.physical.store.machine.finished=a.state.store.machine.finished := effects.1
    cases picked : out.pivot with
    | none =>
      simp only [NativeCappedMarks.Flags,picked] at flags
      simp only [NativeCappedSweep.scan,show (step_ r a.opened a.state).pivot=none from picked]
      apply NativeCappedResidency.blocked bands owns ok ord _ cold rfl
      intro k
      exact ⟨congrArg (·.get k) flags,fun x _ => congrFun leaves x⟩
    | some p =>
      simp only [NativeCappedMarks.Flags,picked] at flags
      let k := p.index
      let sub := d.bounds.get k
      have atK : sub=bands.row k := indices k
      have within_ : Within r sub := NativeColdForce.position slots leaders gaps d f r a.opened a.state picked
      obtain ⟨ik,kj⟩ := (NativeCappedBands.members bands i j k ord).mp (atK ▸ within_)
      change i.val≤k.val at ik
      change k.val≤j.val at kj
      have shorter := NativeColdOrder.excludes r sub within_
      let start := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      have other (x : Fin (m+1)) (ne : x≠k) : EqualAt owns x a start := by
        refine ⟨?_,fun b _ => congrFun leaves b⟩
        change out.opened.get x=_
        rw [flags.2,NativeCappedMarks.get,ite_eq_right ne]
      have marked : start.opened.get k=true := by
        change out.opened.get k=true;rw [flags.2,NativeCappedMarks.get,ite_eq_left rfl]
      let left := if before : r.first.val<sub.first.val then NativeCappedSweep.scan step_ d serve fuel (NativeColdIntervals.left r sub before) start else start
      have left_ : Processed bands owns ok (Before i k) start left := by
        dsimp only [left];split
        · rename_i before
          have fit : r.first.val<(bands.row k).first.val := atK ▸ before
          obtain ⟨u,iu,prev,eq⟩ := NativeCappedBands.left bands i k j ik kj fit
          have scope : NativeColdIntervals.left r sub before=bands.span i u iu := by simpa only [sub,indices] using eq
          rw [scope]
          have prior (x) (hx : Band i u x) : Cold owns x start := by
            have lt : x.val<k.val := by have le := hx.2;omega
            exact NativeCappedResidency.cold_trans owns x (cold x ⟨hx.1,lt.le.trans kj⟩) (other x (fun e => lt.ne (congrArg Fin.val e)))
          have smaller := shorter.1 before
          rw [scope] at smaller
          apply NativeCappedSpatial.relabel bands owns ok (ih i u iu start prior (by omega))
          intro x;simp only [Before,Band];omega
        · rename_i missing
          have none : ¬i.val<k.val := by
            intro lt;apply missing;rw [atK];exact ((bands.residuals i k j ik kj).1).mpr lt
          exact NativeCappedSpatial.relabel bands owns ok (NativeCappedSpatial.skip bands owns ok start)
            (fun x => ⟨fun hx => none (hx.1.trans_lt hx.2),False.elim⟩)
      have keepsK := NativeCappedSpatial.unchanged bands owns ok left_ k (fun hx => lt_irrefl k.val hx.2)
      have still : Untouched owns k left.state.store.machine.finished := fun x h =>
        (keepsK.2 x h).trans ((congrFun leaves x).trans ((cold k ⟨ik,kj⟩).2 x h))
      let mid := hot serve k (serve.first p) left
      have center := NativeCappedResidency.hot_ bands owns ok serve k (serve.first p) left (keepsK.1.trans marked)
        (activate p (NativeCappedMarks.admitted slots gaps d f leaders r a.opened a.state picked) left.state still)
      have first : Processed bands owns ok (Band i k) start mid := by
        apply NativeCappedSpatial.join bands owns ok local_ left_ center
        · rintro x hx rfl;exact lt_irrefl _ hx.2
        · intro x;simp only [Before,Band,Fin.ext_iff];omega
      let right := if after_ : sub.last.val<r.last.val then NativeCappedSweep.scan step_ d serve fuel (NativeColdIntervals.right r sub after_) mid else mid
      have right_ : Processed bands owns ok (After k j) mid right := by
        dsimp only [right];split
        · rename_i after_
          have fit : (bands.row k).last.val<r.last.val := atK ▸ after_
          obtain ⟨u,uj,next,eq⟩ := NativeCappedBands.right bands i k j ik kj fit
          have scope : NativeColdIntervals.right r sub after_=bands.span u j uj := by simpa only [sub,indices] using eq
          rw [scope]
          have prior (x) (hx : Band u j x) : Cold owns x mid := by
            have lt : k.val<x.val := by have le := hx.1;omega
            have clear := NativeCappedResidency.cold_trans owns x (cold x ⟨ik.trans lt.le,hx.2⟩)
              (other x (fun eq => lt.ne (congrArg Fin.val eq.symm)))
            exact NativeCappedResidency.cold_trans owns x clear (NativeCappedSpatial.unchanged bands owns ok first x (fun h => lt.not_ge h.2))
          have smaller := shorter.2 after_
          rw [scope] at smaller
          apply NativeCappedSpatial.relabel bands owns ok (ih u j uj mid prior (by omega))
          intro x;simp only [After,Band];omega
        · rename_i missing
          have none : ¬k.val<j.val := by
            intro lt;apply missing;rw [atK];exact ((bands.residuals i k j ik kj).2.1).mpr lt
          exact NativeCappedSpatial.relabel bands owns ok (NativeCappedSpatial.skip bands owns ok mid)
            (fun x => ⟨fun hx => none (hx.1.trans_le hx.2),False.elim⟩)
      have full : Processed bands owns ok (Band i j) start right := by
        apply NativeCappedSpatial.join bands owns ok local_ first right_
        · intro x a b;exact b.1.not_ge a.2
        · intro x;simp only [Band,After];omega
      simp only [NativeCappedSweep.scan,show (step_ r a.opened a.state).pivot=some p from picked]
      apply NativeCappedResidency.changeStart bands owns ok (a:=a) full rfl
      intro x hx;apply other; rintro rfl;exact hx ⟨ik,kj⟩

end UndirectedSSSP.NativeCappedRangeState
