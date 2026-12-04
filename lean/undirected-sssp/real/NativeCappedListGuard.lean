import NativeCappedCallGuard
import NativeCappedFrontierFrame

/-! Each actual call in the ordered frame has its own rank frontier and current input cache. -/
noncomputable section
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeCappedListGuard

open scoped NNReal
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockMachine (Frame)
open NativeColdOrder (Acc Service hot length Item)
open NativeColdIntervals (Range Within)
open NativeColdPivot (Directory)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open NativeCappedFenceSweep (Bank Needs Following Good)
open NativeCappedFinalRoster (Piece raw area total)
open NativeCappedSpatial (MemoOK Local Done)
open NativeCappedSavedRoster (Pre)
open NativeCappedBandFrontier (Frontier boundary)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {full : MarkTree.Tree ℝ} {A T V I M : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {zone : Range h}
variable (bands : NativeColdBands.Children zone m) (slots : Handles A h) (leaders : Array (Index h))
variable (gaps : Children G pts m) (d : Directory h m) (f : Frame w) (owns : Fin (m+1) → A → Prop)
variable (need : Needs h m M) (pre post : MemoOK A M m) (serve : Service A T full h m M) (P : State A T full h → Prop)

variable (laws : NativeCappedFrontierFrame.Laws bands slots leaders gaps d f owns need pre post serve P)
local notation "item" => NativeCappedFrameState.step bands slots leaders gaps d f serve
local notation "step_" => NativeColdForce.step slots leaders gaps d f
open NativeCappedFrontierFrame (first last skip extent ordered)
variable (goal : NativeCappedCallTrace.Call A T M full h m → Prop)
structure Issued : Prop where
  cold : ∀(p : NativeColdPivot.Pivot A h m),f.slice.Contains p.key → ∀(s : State A T full h) mask,Bank slots s mask →
    NativeCappedPartitionStep.Idle mask (d.bounds.get p.index) → NativeCappedSpatial.Untouched owns p.index s.store.machine.finished →
    Frontier owns f p.index.val s → P s → goal ⟨p.index,serve.first p,s⟩
  warm : ∀i mem (s : State A T full h) mask,Bank slots s mask→Good d need mask (.hot i mem)→pre i mem s.store.machine.finished→
    Frontier owns f i.val s → P s → goal ⟨i,mem,s⟩
variable (issued : Issued slots d f owns need pre serve P goal)
include laws issued
theorem sweep (xs : List (Piece M m)) (n : Nat) (a : Acc A T full h m M) (mask : Index h → Prop) (bank : Bank slots a.state mask)
    (ready : ∀p∈xs,Pre owns pre p a) (good : ∀p∈xs,Good d need mask (raw bands p))
    (sorted : xs.Pairwise (fun p q => Following (NativeCappedFenceSweep.area d (raw bands p)) (NativeCappedFenceSweep.area d (raw bands q))))
    (lower : ∀p∈xs,n≤(first p).val) (holes : ∀i,n≤i.val → ¬total xs i → Done owns i a.state.store.machine.finished)
    (clock : Frontier owns f n a.state) (old : P a.state) :
    ∀e∈NativeCappedCallTrace.sweep step_ d serve (xs.map (raw bands)) a,goal e := by
  induction xs generalizing n a mask with
  | nil => simp [NativeCappedCallTrace.sweep]
  | cons p ps ih =>
    obtain ⟨ahead,rest⟩ := List.pairwise_cons.mp sorted
    have early (q) (mem : q∈ps) := ordered bands d laws.scan.indexed p q (ahead q mem)
    have start := lower p List.mem_cons_self
    have ends : (first p).val≤(last p).val := by cases p with | cold i j o => exact o | hot => exact le_rfl
    have constant := skip f owns n (first p).val start a.state clock (by
      intro i low high;apply holes i low
      rintro ⟨q,member,here⟩
      have le : (first p).val≤(first q).val := by
        rcases List.mem_cons.mp member with rfl|mem
        · exact le_rfl
        · exact ends.trans (early q mem).le
      exact high.not_ge (le.trans ((extent q i).mp here).1))
    let mid := item p a
    have taken := NativeCappedFrontierFrame.piece bands slots leaders gaps d f owns need pre post serve P laws p a mask bank (ready p List.mem_cons_self) (good p List.mem_cons_self) constant old
    have flags := NativeCappedFrameState.piece bands slots leaders gaps d laws.scan.indexed f owns pre post laws.scan.local_ serve laws.scan.returned laws.resume_ p a (ready p List.mem_cons_self)
    obtain ⟨next,_,fences⟩ := NativeCappedFenceFrame.piece slots leaders gaps d need f serve ⟨laws.scan.fences,laws.fence⟩ (raw bands p) a mask bank (good p List.mem_cons_self)
    have equal : mid=NativeCappedFenceFrame.applyItem slots leaders gaps d f serve a (raw bands p) := by cases p <;> rfl
    have outside (i : Fin (m+1)) (past : (last p).val<i.val) := NativeCappedSpatial.unchanged bands owns post flags i (fun here => past.not_ge ((extent p i).mp here).2)
    have call := ih ((last p).val+1) mid next (equal ▸ fences.bank) (fun q mem =>
      NativeCappedSavedRoster.localPre owns pre laws.local_ q (ready q (List.mem_cons_of_mem _ mem))
        (fun i site => outside i ((early q mem).trans_le ((extent q i).mp site).1)))
      (fun q mem => NativeCappedFenceSweep.carry d need _ (.inr (ahead q mem)) fences.protect (good q (List.mem_cons_of_mem _ mem)))
      rest (fun q mem => early q mem) (by
        intro i past absent a_ own
        change (last p).val<i.val at past
        apply (outside i past).2 a_ own |>.trans
        exact holes i (start.trans (ends.trans past.le)) (by
          rintro ⟨q,in_,here⟩
          rcases List.mem_cons.mp in_ with rfl|mem
          · exact past.not_ge ((extent q i).mp here).2
          · exact absent ⟨q,mem,here⟩) a_ own) taken.1 taken.2
    cases p with
    | cold i j le =>
      intro e found
      rcases List.mem_append.mp found with head|tail
      · exact NativeCappedCallGuard.scan bands slots leaders gaps d f owns need post serve P laws.scan goal issued.cold
          _ i j le a mask (ready _ List.mem_cons_self) le_rfl bank ((NativeCappedFenceSweep.cold ..).mp (good _ List.mem_cons_self)) constant old e head
      · exact call e tail
    | hot i mem =>
      intro e found
      rcases List.mem_cons.mp found with rfl|tail
      · exact issued.warm i mem a.state mask bank (good _ List.mem_cons_self) (ready _ List.mem_cons_self).2 constant old
      · exact call e tail
end UndirectedSSSP.NativeCappedListGuard
