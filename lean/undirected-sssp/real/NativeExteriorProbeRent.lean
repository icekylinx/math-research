import NativeExteriorProbePopulation
import NativeCappedWaitingFrame
import NativeCappedWaitingLedger

/-! Pay a half width per surviving interval when one exterior cut
divides a native frame. Moving the accounting instant within a
nominal cell changes the reserve by at most that distance per cold
interval. Any reduction in the number of intervals is charged to
actual first child openings. -/
noncomputable section
namespace UndirectedSSSP.NativeExteriorProbeRent
open scoped NNReal BigOperators
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open NativeColdOrder (Item Service)
open NativeCappedProbeCounts (cold)
open NativeGapRelease (Children bank)
open NativeClockGaps (Anchors)
open NativeCappedWaitingPotential (unit value total)
open NativeCappedWaitingLedger (rent)
open NativeClockMachine (Frame)
open NativeColdIntervals (Range)
open NativeColdProgram (Loop)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativeColdPivot (Directory)
open NativeCappedWaitingScan (Drop)
open NativeCappedSpatial (MemoOK)
open NativeCappedFenceSweep (Bank Needs)
open NativeColdPhysical (State)
variable {A T V I M : Type} {G : OriginalOutput.Graph V ℝ≥0 I} {pts : Anchors A V} {zone : Range h}
variable (bands : NativeColdBands.Children zone m) (c : Children G pts m)

theorem shift (key : A→ℝ) (w a b : ℝ) (le : a≤b) (xs : List (Item M h m)) :
    total bands c key w a xs≤total bands c key w b xs+(cold xs:ℝ)*(b-a) := by
  induction xs with
  | nil => simp [total,cold]
  | cons e more ih =>
    cases e with
    | hot i memo => simpa only [total,List.map_cons,value,List.sum_cons,zero_add,cold] using ih
    | cold r =>
      have one : value (M:=M) bands c key w a (.cold r)≤value (M:=M) bands c key w b (.cold r)+(b-a) := by
        simp only [value]
        cases read : NativeCappedWaitingPotential.endpoints bands r with
        | none => simpa only [Option.map_none,Option.getD_none,zero_add] using sub_nonneg.mpr le
        | some e =>
          simp only [Option.map_some,Option.getD_some,unit]
          apply max_le
          · linarith [le_max_left (0:ℝ) (min (key (c.anchor.get e.1)) (key (c.anchor.get e.2))+w-b)]
          · linarith [le_max_right (0:ℝ) (min (key (c.anchor.get e.1)) (key (c.anchor.get e.2))+w-b)]
      simp only [total,List.map_cons,List.sum_cons,cold,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at ih ⊢
      linarith

theorem moved (w cap a b : ℝ) (le : a≤b) (s : Loop A T full h m M) :
    rent bands c w cap a s≤rent bands c w cap b s+(cold s.items:ℝ)*(b-a) := by
  have paid := shift bands c (fun x => min (s.physical.store.machine.key x) cap) w a b le s.items
  unfold rent
  linarith

theorem half (w cap nominal lo hi : ℝ) (begin_ : nominal≤lo) (wide : w/2≤hi-lo) (end_ : hi≤nominal+w)
    (before after : Loop A T full h m M) (starts : Nat) (count : cold before.items≤cold after.items+starts)
    (paid : (cold after.items:ℝ)*w+rent bands c w cap (nominal+w) after≤rent bands c w cap nominal before)
    (pos : 0<w) :
    (cold after.items:ℝ)*(w/2)+rent bands c w cap hi after≤rent bands c w cap lo before+(starts:ℝ)*w := by
  have left := moved bands c w cap nominal lo begin_ before
  have right := moved bands c w cap hi (nominal+w) end_ after
  have small : (cold before.items:ℝ)≤(cold after.items:ℝ)+(starts:ℝ) := by exact_mod_cast count
  have visible : lo-nominal≤w := by linarith
  nlinarith [mul_le_mul_of_nonneg_right small (sub_nonneg.mpr begin_),mul_le_mul_of_nonneg_left visible (Nat.cast_nonneg starts),
    mul_le_mul_of_nonneg_left wide (Nat.cast_nonneg (cold after.items))]

variable [DecidableEq A] (f : Frame w) (slots : Handles A h) (leaders : Array (Index h)) (d : Directory h m)
variable (serve : Service A T full h m M) (visits : ∀i memo s,Drop s (serve.visit i memo s).1)
include visits in
theorem actual (owns : Fin (m+1)→A→Prop) (named : ∀i,owns i (c.anchor.get i))
    (need : Needs h m M) (pre post : MemoOK A M m) (P : State A T full h→Prop)
    (law : NativeCappedFrontierFrame.Laws bands slots leaders c d f owns need pre post serve P)
    (s : Loop A T full h m M) (mask : Index h→Prop) (bank_ : Bank slots s.physical mask)
    (fences : NativeCappedFenceFrames.Ready d need zone s.items mask)
    (stock : NativeCappedCheckpoint.Stored bands owns pre s.opened s.items s.physical.store.machine.finished)
    (clock : NativeCappedFrontierFrames.All owns f.slice.lower s.physical) (old : P s.physical)
    (started : ∀x,s.physical.store.machine.reached (c.anchor.get x)≤f.nominal+w)
    (lo hi : ℝ) (from_ : f.nominal≤lo) (span : w/2≤hi-lo) (to_ : hi≤f.nominal+w) :
    let r := NativeCappedSweep.frame (NativeColdForce.step slots leaders c d f) d serve s.items s.opened s.physical
    let out : Loop A T full h m M := ⟨r.1.state,r.1.opened,r.2⟩
    (cold r.2:ℝ)*(w/2)+rent bands c w f.cap hi out≤rent bands c w f.cap lo s+(r.1.starts:ℝ)*w := by
  have frame := NativeCappedWaitingFrame.frame bands c f slots leaders d serve visits owns named need pre post P law s mask bank_ fences stock clock old started
  have count := NativeExteriorProbePopulation.actual d serve slots leaders c f s.items s.opened s.physical
  apply half bands c w f.cap f.nominal lo hi from_ span to_ s _ _ count _ f.positive
  change _+(total bands c (NativeCappedWaitingPotential.atCap f _) w (f.nominal+w) _+bank c w _)≤_
  rw [←add_assoc]
  exact frame

end UndirectedSSSP.NativeExteriorProbeRent
