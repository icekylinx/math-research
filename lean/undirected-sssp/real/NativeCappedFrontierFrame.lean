import NativeCappedFrontierScan
import NativeCappedFenceFrame
import NativeCappedFrameState

/-! A complete frame threads the price frontier through the actual
sorted cold/hot roster. Gaps between records contain only already
retired physical children, including leading and trailing gaps. -/

noncomputable section
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeCappedFrontierFrame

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

def first : Piece M m → Fin (m+1)
  | .cold i _ _ => i
  | .hot i _ => i

def last : Piece M m → Fin (m+1)
  | .cold _ j _ => j
  | .hot i _ => i

theorem extent (p : Piece M m) (i : Fin (m+1)) : area p i ↔ (first p).val≤i.val ∧ i.val≤(last p).val := by
  cases p with
  | cold => rfl
  | hot j mem =>
    change i=j ↔ j.val≤i.val ∧ i.val≤j.val
    exact ⟨fun e => e ▸ ⟨le_rfl,le_rfl⟩,fun h => Fin.ext (le_antisymm h.2 h.1)⟩

theorem ordered (indexed : ∀i,d.bounds.get i=bands.row i) (p q : Piece M m)
    (before : Following (NativeCappedFenceSweep.area d (raw bands p)) (NativeCappedFenceSweep.area d (raw bands q))) : (last p).val<(first q).val := by
  have ends (x : Piece M m) : (NativeCappedFenceSweep.area d (raw bands x)).first=(bands.row (first x)).first ∧
      (NativeCappedFenceSweep.area d (raw bands x)).last=(bands.row (last x)).last := by
    cases x with
    | cold => exact ⟨rfl,rfl⟩
    | hot i mem => exact ⟨congrArg (·.first) (indexed i),congrArg (·.last) (indexed i)⟩
  unfold Following at before
  rw [(ends p).2,(ends q).1] at before
  by_contra! back
  rcases lt_or_eq_of_le back with wrong|eq
  · exact (bands.separated wrong).not_ge ((bands.row (last p)).ordered.trans (before.le.trans (bands.row (first q)).ordered))
  · rw [show first q=last p from Fin.ext eq] at before
    exact before.not_ge (bands.row (last p)).ordered

omit [DecidableEq A] in
theorem skip (n u : Nat) (le : n≤u) (s : State A T full h) (clock : Frontier owns f n s)
    (retired : ∀i,n≤i.val → i.val<u → Done owns i s.store.machine.finished) : Frontier owns f u s := by
  intro i a here live
  by_cases low : i.val<n
  · simpa only [boundary,ite_eq_left low,ite_eq_left (low.trans_le le)] using clock i a here live
  · by_cases high : i.val<u
    · rw [retired i (Nat.le_of_not_gt low) high a here] at live;contradiction
    · simpa only [boundary,ite_eq_right low,ite_eq_right high] using clock i a here live

structure Laws : Prop where
  scan : NativeCappedFrontierScan.Laws bands slots leaders gaps d f owns need post serve P
  local_ : Local owns pre
  resume_ : ∀i mem s,pre i mem s.store.machine.finished → NativeCappedResidency.Returned owns post i s (serve.visit i mem s)
  fence : ∀i mem (s : State A T full h) mask,Bank slots s mask → Good d need mask (.hot i mem) →
    NativeCappedFenceSweep.Visit slots d need serve i mem s mask
  warm : ∀i mem (s : State A T full h) mask,Bank slots s mask → Good d need mask (.hot i mem) → pre i mem s.store.machine.finished →
    Frontier owns f i.val s → P s → Frontier owns f (i.val+1) (serve.visit i mem s).1 ∧ P (serve.visit i mem s).1

variable (laws : Laws bands slots leaders gaps d f owns need pre post serve P)
local notation "item" => NativeCappedFrameState.step bands slots leaders gaps d f serve
local notation "step_" => NativeColdForce.step slots leaders gaps d f
include laws in
theorem piece (p : Piece M m) (a : Acc A T full h m M) (mask : Index h → Prop) (bank : Bank slots a.state mask)
    (ready : Pre owns pre p a) (good : Good d need mask (raw bands p)) (clock : Frontier owns f (first p).val a.state) (old : P a.state) :
    Frontier owns f ((last p).val+1) (item p a).state ∧ P (item p a).state := by
  cases p with
  | cold i j ord =>
    exact NativeCappedFrontierScan.scan bands slots leaders gaps d f owns need post serve P laws.scan _ i j ord a mask ready le_rfl bank
      ((NativeCappedFenceSweep.cold ..).mp good) clock old
  | hot i mem => exact laws.warm i mem a.state mask bank good ready.2 clock old

include laws in
theorem sweep (xs : List (Piece M m)) (n : Nat) (a : Acc A T full h m M) (mask : Index h → Prop) (bank : Bank slots a.state mask)
    (ready : ∀p∈xs,Pre owns pre p a) (good : ∀p∈xs,Good d need mask (raw bands p))
    (sorted : xs.Pairwise (fun p q => Following (NativeCappedFenceSweep.area d (raw bands p)) (NativeCappedFenceSweep.area d (raw bands q))))
    (lower : ∀p∈xs,n≤(first p).val) (holes : ∀i,n≤i.val → ¬total xs i → Done owns i a.state.store.machine.finished)
    (clock : Frontier owns f n a.state) (old : P a.state) :
    let b := NativeCappedSweep.sweep step_ d serve (xs.map (raw bands)) a
    Frontier owns f (m+1) b.state ∧ P b.state := by
  induction xs generalizing n a mask with
  | nil =>
    intro b
    change Frontier owns f (m+1) a.state ∧ P a.state
    by_cases bounded : n≤m+1
    · exact ⟨skip f owns n _ bounded _ clock (fun i ni _ => holes i ni (by simp [total])),old⟩
    · exact ⟨fun i v h => by simpa only [boundary,ite_eq_left i.isLt,ite_eq_left (i.isLt.trans (Nat.lt_of_not_ge bounded))] using clock i v h,old⟩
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
    have taken := piece bands slots leaders gaps d f owns need pre post serve P laws p a mask bank (ready p List.mem_cons_self) (good p List.mem_cons_self) constant old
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
    cases p <;> exact call

end UndirectedSSSP.NativeCappedFrontierFrame
